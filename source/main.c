/*
 * New York Roam - Nintendo 3DS port (libctru + citro3d)
 *
 * Top screen    : 3D city (long draw distance, fog, textured buildings)
 * Bottom screen : map with your position. Drag the stylus to look around.
 *
 *   D-pad        walk (up/down forward/back, left/right strafe)
 *   Circle pad   look around
 *   L / R        turn left / right
 *   X / B        look up / down
 *   Hold A       run
 *   START        exit to Homebrew Launcher
 */
#include <3ds.h>
#include <citro3d.h>
#include <stdbool.h>
#include <math.h>
#include <string.h>
#include <stdlib.h>
#include "shbin.h"

/* ---------- world constants (same as the HTML and DS versions) ---------- */
enum { AW = 16, SW = 7, CX = 64, CZ = 20, OX = 14, NX = 50, SK = 50, NM = 254, NZ = SK + NM + 10 };
enum { LW = 14, LD = 8, LG = 15, LX = 17 };
#define W (NX * CX)
#define D (NZ * CZ)

#define DRAW_R 320.0f        /* draw distance in metres */
#define EYE 1.7f
#define MAXV 90000           /* vertex budget per frame (6 per quad) */

#define CLEAR_COLOR 0xBD7A6BFF
#define FOG_COLOR   0xFF6B7ABD   /* ABGR, same colour as CLEAR_COLOR */

#define DISPLAY_TRANSFER_FLAGS \
    (GX_TRANSFER_FLIP_VERT(0) | GX_TRANSFER_OUT_TILED(0) | GX_TRANSFER_RAW_COPY(0) | \
     GX_TRANSFER_IN_FORMAT(GX_TRANSFER_FMT_RGBA8) | GX_TRANSFER_OUT_FORMAT(GX_TRANSFER_FMT_RGB8) | \
     GX_TRANSFER_SCALING(GX_TRANSFER_SCALE_NO))

/* If looking/turning feels backwards, change this to -1.0f */
#define VIEW_SIGN 1.0f

/* ---------- utility ---------- */
static int clampi(int v, int a, int b) { return v < a ? a : v > b ? b : v; }
static float clampf(float v, float a, float b) { return v < a ? a : v > b ? b : v; }
static int fdivi(int a, int b) { int q = a / b; if ((a % b) && ((a < 0) != (b < 0))) q--; return q; }
static int rdiv(int n, int d) { return fdivi(2 * n + d, 2 * d); }
static int gj(int km) { return NZ - 1 - (SK + km); }

static u32 hs(u32 a, u32 b, u32 c) {
    u32 h = a * 374761393u + b * 668265263u + c * 2246822519u + 0x9E3779B1u;
    h = (h ^ (h >> 13)) * 1274126177u;
    return h ^ (h >> 16);
}
static int rn(u32 a, u32 b, u32 c, int m) { return (int)(hs(a, b, c) % (u32)m); }

/* ---------- terrain ---------- */
static const short KP[13][3] = {
    {0,5,8},{6,4,9},{16,3,9},{30,2,10},{46,0,11},{60,0,12},{100,0,12},
    {140,0,11},{150,1,11},{175,2,10},{200,3,9},{225,4,8},{253,5,8}
};
static short lo[NM], hi[NM];
static u8 TY[NX * NZ];   /* 0 water, 1 city, 2 park, 3 airport */

static int tyOf(int i, int j) {
    int km = NZ - 1 - j - SK, kc = clampi(km, 0, NM - 1), a = i - OX;
    if (a >= 0 && a < 13 && km >= 0 && km < NM && a >= lo[kc] && a <= hi[kc])
        return (a >= 4 && a <= 6 && km >= 91 && km <= 142) ? 2 : 1;
    if (i >= OX + 6 && i <= OX + 7 && km >= -14 && km <= -11) return 2;
    {
        int m = OX + lo[kc] - 6; if (m > 9) m = 9;
        if (i <= m && km >= -20 && km <= 235) return i >= (km > 150 ? 5 : 0) ? 1 : 0;
    }
    if (i >= OX + hi[kc] + 4) {
        if (i >= 36 && i <= 41 && km >= 96 && km <= 118) return 3;
        if (i >= 34 && i <= 35 && km >= -26 && km <= -18) return 2;
        return 1;
    }
    return 0;
}
static int land(int i, int j) { return i >= 0 && j >= 0 && i < NX && j < NZ && TY[i * NZ + j] > 0; }
static int isPark(int i, int j) { return i >= 0 && j >= 0 && i < NX && j < NZ && TY[i * NZ + j] >= 2; }

static int BR[8][3], nBR = 0;   /* bridges: xa, xb, z (metres) */
static int gz(int km) { return gj(km) * CZ + CZ / 2; }

static void initWorld(void) {
    for (int k = 0; k < NM; k++)
        for (int q = 1; q < 13; q++)
            if (k <= KP[q][0]) {
                int d = KP[q][0] - KP[q - 1][0];
                lo[k] = KP[q - 1][1] + rdiv((KP[q][1] - KP[q - 1][1]) * (k - KP[q - 1][0]), d);
                hi[k] = KP[q - 1][2] + rdiv((KP[q][2] - KP[q - 1][2]) * (k - KP[q - 1][0]), d);
                break;
            }
    for (int i = 0; i < NX; i++)
        for (int j = 0; j < NZ; j++) TY[i * NZ + j] = (u8)tyOf(i, j);
    static const int ebk[4] = {20, 12, 32, 91};
    for (int n = 0; n < 4; n++) {
        int km = ebk[n];
        BR[nBR][0] = (OX + hi[km] + 1) * CX; BR[nBR][1] = (OX + hi[km] + 4) * CX; BR[nBR][2] = gz(km); nBR++;
    }
    BR[nBR][0] = 10 * CX; BR[nBR][1] = (OX + lo[210]) * CX; BR[nBR][2] = gz(210); nBR++;
}

/* ---------- player ---------- */
static float px, pz, yaw, pitch;   /* metres, radians */
#define ES_I (OX + 6)
#define ES_J (gj(66))

static int blocked(float x, float z) {
    for (int q = 0; q < nBR; q++)
        if (x >= BR[q][0] - 8 && x <= BR[q][1] + 8 && fabsf(z - BR[q][2]) < 6) return 0;
    if (x < 0 || z < 0) return 1;
    int i = (int)(x / CX), j = (int)(z / CZ);
    if (!land(i, j)) return 1;
    if (isPark(i, j)) return 0;
    float lx = x - i * CX, lz = z - j * CZ;
    return lx > 9.15f && lx < 54.85f && lz > 5.15f && lz < 14.85f;
}

/* ---------- colours ---------- */
typedef struct { float r, g, b; } Col;
#define C5(r, g, b) { (r) / 31.0f, (g) / 31.0f, (b) / 31.0f }
static Col sh(Col c, float k) { Col o = { c.r * k, c.g * k, c.b * k }; return o; }
static const Col TINT[4][6] = {
    { C5(25,18,15), C5(22,15,12), C5(26,20,16), C5(21,13,11), C5(26,22,17), C5(23,17,13) },
    { C5(27,25,22), C5(28,26,21), C5(25,23,20), C5(23,21,18), C5(26,24,24), C5(25,22,19) },
    { C5(27,26,24), C5(23,22,21), C5(28,27,24), C5(21,21,20), C5(26,25,22), C5(25,24,22) },
    { C5(20,22,24), C5(18,21,23), C5(22,24,25), C5(16,18,20), C5(20,21,23), C5(19,21,23) }
};
static const short TH[4][2] = { {12,18}, {22,32}, {38,52}, {60,85} };
static const Col K_ROAD = C5(6,6,8), K_WALK = C5(23,22,20), K_GRASS = C5(9,15,7),
                 K_TARMAC = C5(14,14,15), K_WATER = C5(5,11,17), K_DECK = C5(14,14,15);

/* ---------- lots ---------- */
typedef struct { int t, c1, c2, so; float h; Col tint; } Lot;
static void lotInfo(int i, int j, int n, Lot *L) {
    int km0 = NZ - 1 - j - SK, kc = clampi(km0, 0, NM - 1), tl;
    if (i >= OX && i < OX + 13) tl = kc < 100 ? 100 : kc < 160 ? 60 : 30;
    else if (i < OX && i >= OX + lo[kc] - 9 && kc < 100) tl = 90;
    else tl = 20;
    u32 id = (u32)(i * NZ + j), nn = (u32)n;
    int r = rn(id, nn, 1, 1000) * (30 + 70 * tl / 100) / 100;
    int t = r < 350 ? 0 : r < 650 ? 1 : r < 900 ? 2 : 3;
    L->t = t;
    L->h = TH[t][0] + (TH[t][1] - TH[t][0]) * rn(id, nn, 2, 1000) / 1000.0f;
    L->tint = TINT[t][rn(id, nn, 3, 6)];
    L->so = rn(id, nn, 7, 32);
    L->c1 = L->c2 = 0;
    if (t >= 2) {
        L->c1 = 12 + rn(id, nn, 4, 8);
        if (t == 3 && rn(id, nn, 5, 100) < 65) L->c2 = 8 + rn(id, nn, 6, 8);
    }
}

/* ---------- GPU state ---------- */
typedef struct { float x, y, z, u, v, r, g, b; } Vtx;
static Vtx *vbo;
static int nv;
static float oX, oY, oZ;            /* current origin offset (camera-relative) */
static C3D_Tex tex;
static C3D_Mtx projM, viewM, vpM;
static int uLoc_projection;
static DVLB_s *vshader_dvlb;
static shaderProgram_s program;
static C3D_RenderTarget *topTarget;

static void V(float x, float y, float z, float u, float v, Col c) {
    if (nv >= MAXV) return;
    Vtx *p = &vbo[nv++];
    p->x = x + oX; p->y = y + oY; p->z = z + oZ; p->u = u; p->v = v; p->r = c.r; p->g = c.g; p->b = c.b;
}
/* quad from 4 corners with 4 uv pairs */
static void quad(float x0, float y0, float z0, float u0, float v0,
                 float x1, float y1, float z1, float u1, float v1,
                 float x2, float y2, float z2, float u2, float v2,
                 float x3, float y3, float z3, float u3, float v3, Col c) {
    V(x0,y0,z0,u0,v0,c); V(x1,y1,z1,u1,v1,c); V(x2,y2,z2,u2,v2,c);
    V(x0,y0,z0,u0,v0,c); V(x2,y2,z2,u2,v2,c); V(x3,y3,z3,u3,v3,c);
}
#define WU (1.5f / 32.0f)   /* a pure white texel: flat-coloured faces sample here */
#define WV (0.5f / 32.0f)
static void flat(float x0, float z0, float x1, float z1, float y, Col c) {
    quad(x0,y,z0,WU,WV, x1,y,z0,WU,WV, x1,y,z1,WU,WV, x0,y,z1,WU,WV, c);
}
/* box: textured walls + flat roof */
static void box(float x0, float x1, float y0, float y1, float z0, float z1, Col c, int so) {
    float u0 = so / 32.0f, uw = (x1 - x0) / 14.0f, ud = (z1 - z0) / 14.0f, vh = (y1 - y0) / 16.0f;
    Col cf = c, cb = sh(c, 0.82f), cs = sh(c, 0.7f);
    quad(x0,y0,z0,u0,vh, x1,y0,z0,u0+uw,vh, x1,y1,z0,u0+uw,0, x0,y1,z0,u0,0, cf);
    quad(x0,y0,z1,u0,vh, x1,y0,z1,u0+uw,vh, x1,y1,z1,u0+uw,0, x0,y1,z1,u0,0, cb);
    quad(x0,y0,z0,u0,vh, x0,y0,z1,u0+ud,vh, x0,y1,z1,u0+ud,0, x0,y1,z0,u0,0, cs);
    quad(x1,y0,z0,u0,vh, x1,y0,z1,u0+ud,vh, x1,y1,z1,u0+ud,0, x1,y1,z0,u0,0, cs);
    flat(x0, z0, x1, z1, y1, sh(c, 0.72f));
}

static void drawCell(int i, int j, float camx, float camz) {
    oX = i * CX - camx; oY = -EYE; oZ = j * CZ - camz;
    int ty = TY[i * NZ + j];
    flat(0, 0, CX, CZ, 0.0f, ty == 3 ? K_TARMAC : K_ROAD);
    flat(8, 3.5f, 56, 16.5f, 0.25f, ty == 2 ? K_GRASS : ty == 3 ? K_TARMAC : K_WALK);
    if (ty >= 2 || (i == ES_I && j == ES_J)) return;
    for (int n = 0; n < 3; n++) {
        Lot L; lotInfo(i, j, n, &L);
        float x0 = LX - LW / 2 + n * LG, x1 = x0 + LW, z0 = CZ / 2 - LD / 2, z1 = CZ / 2 + LD / 2;
        float top = 0.25f + L.h;
        box(x0, x1, 0.25f, top, z0, z1, L.tint, L.so);
        if (L.c1) {
            float t2 = top + L.c1;
            box(x0 + 2.5f, x1 - 2.5f, top, t2, CZ / 2 - 2.4f, CZ / 2 + 2.4f, L.tint, L.so);
            if (L.c2) {
                float mx = (x0 + x1) / 2;
                box(mx - 2.75f, mx + 2.75f, t2, t2 + L.c2, CZ / 2 - 1.5f, CZ / 2 + 1.5f, L.tint, L.so);
            }
        }
    }
}

static void drawTower(float camx, float camz) {
    oX = ES_I * CX - camx; oY = -EYE; oZ = ES_J * CZ - camz;
    if (fabsf(oX) > 380 || fabsf(oZ) > 380) return;
    Col st = C5(27,26,23);
    float cx = 32, cz = 10;
    box(cx - 16, cx + 16, 0, 64, cz - 9, cz + 9, st, 3);
    box(cx - 10, cx + 10, 64, 100, cz - 6.5f, cz + 6.5f, st, 9);
    box(cx - 4.5f, cx + 4.5f, 100, 122, cz - 4.5f, cz + 4.5f, st, 17);
    Col gl = C5(31,29,18);
    quad(cx-0.6f,122,cz,WU,WV, cx+0.6f,122,cz,WU,WV, cx+0.1f,156,cz,WU,WV, cx-0.1f,156,cz,WU,WV, gl);
    quad(cx,122,cz-0.6f,WU,WV, cx,122,cz+0.6f,WU,WV, cx,156,cz+0.1f,WU,WV, cx,156,cz-0.1f,WU,WV, gl);
}

static void drawBridges(float camx, float camz) {
    for (int q = 0; q < nBR; q++) {
        float dx = (BR[q][0] + BR[q][1]) * 0.5f - camx, dz = BR[q][2] - camz;
        float half = (BR[q][1] - BR[q][0]) * 0.5f;
        if (fabsf(dx) > DRAW_R + half || fabsf(dz) > DRAW_R) continue;
        oX = BR[q][0] - camx; oY = -EYE; oZ = BR[q][2] - camz;
        float len = (float)(BR[q][1] - BR[q][0]);
        for (float a = 0; a < len; a += 32)
            flat(a, -7, a + 32 < len ? a + 32 : len, 7, 0.3f, K_DECK);
    }
}

static void renderWorld(void) {
    float camx = px, camz = pz;
    float s = sinf(yaw), c = cosf(yaw);
    nv = 0;

    /* water plane around the camera */
    oX = 0; oY = -EYE; oZ = 0;
    /* tiled so the per-vertex fog is accurate (one huge quad would fog evenly) */
    for (float wz = -420; wz < 420; wz += 60)
        for (float wx = -420; wx < 420; wx += 60)
            flat(wx, wz, wx + 60, wz + 60, -0.5f, K_WATER);

    int pi = (int)(camx / CX), pj = (int)(camz / CZ);
    int ri = (int)(DRAW_R / CX) + 1, rj = (int)(DRAW_R / CZ) + 1;
    for (int j = pj - rj; j <= pj + rj; j++)
        for (int i = pi - ri; i <= pi + ri; i++) {
            if (!land(i, j)) continue;
            float dx = i * CX + CX / 2 - camx, dz = j * CZ + CZ / 2 - camz, d2 = dx * dx + dz * dz;
            if (d2 > DRAW_R * DRAW_R) continue;
            float dot = -dx * s - dz * c;
            if (d2 > 90 * 90 && dot < -40) continue;   /* behind us */
            drawCell(i, j, camx, camz);
        }
    drawBridges(camx, camz);
    drawTower(camx, camz);
}

/* ---------- bottom screen map ---------- */
static u8 mapBuf[240 * 320 * 3];   /* framebuffer layout: column-major, BGR */
static void putPx(u8 *b, int x, int y, u8 r, u8 g, u8 bl) {
    if (x < 0 || x >= 320 || y < 0 || y >= 240) return;
    u8 *p = b + (x * 240 + (239 - y)) * 3;
    p[0] = bl; p[1] = g; p[2] = r;
}
static void buildMap(void) {
    for (int y = 0; y < 240; y++)
        for (int x = 0; x < 320; x++) {
            int i = x * NX / 320, j = y * NZ / 240;
            u8 r = 40, g = 90, b = 140;
            if (land(i, j)) {
                int t = TY[i * NZ + j];
                if (t == 2) { r = 70; g = 125; b = 56; }
                else if (t == 3) { r = 125; g = 125; b = 132; }
                else if (i >= OX && i < OX + 13) { r = 210; g = 204; b = 178; }
                else { r = 168; g = 160; b = 144; }
            }
            putPx(mapBuf, x, y, r, g, b);
        }
    int tx = (int)((ES_I * CX + CX / 2) * 320.0f / W), ty = (int)(ES_J * CZ * 240.0f / D);
    for (int dy = -2; dy <= 2; dy++) for (int dx = -2; dx <= 2; dx++) putPx(mapBuf, tx + dx, ty + dy, 250, 200, 30);
}
static void drawMap(void) {
    u16 w, h;
    u8 *fb = gfxGetFramebuffer(GFX_BOTTOM, GFX_LEFT, &w, &h);
    memcpy(fb, mapBuf, sizeof(mapBuf));
    int x = (int)(px * 320.0f / W), y = (int)(pz * 240.0f / D);
    for (int dy = -2; dy <= 2; dy++) for (int dx = -2; dx <= 2; dx++) putPx(fb, x + dx, y + dy, 250, 50, 40);
    putPx(fb, x + (int)(-sinf(yaw) * 7), y + (int)(-cosf(yaw) * 7), 255, 255, 255);
    putPx(fb, x + (int)(-sinf(yaw) * 5), y + (int)(-cosf(yaw) * 5), 255, 255, 255);
    gfxFlushBuffers();
    gfxScreenSwapBuffers(GFX_BOTTOM, false);
}

/* ---------- setup ---------- */
static u32 facade[32 * 32];
static void buildTexture(void) {
    for (int y = 0; y < 32; y++)
        for (int x = 0; x < 32; x++) {
            int cx = x >> 3, cy = y >> 3, lx = x & 7, ly = y & 7;
            u32 c = 0xFFFFFFFF;   /* wall: white (tinted by vertex colour) */
            if (lx >= 2 && lx <= 5 && ly >= 1 && ly <= 5) {
                c = rn(cx, cy, 99, 100) < 45 ? 0xFFDC64FF : 0x0F121CFF;   /* lit / dark window */
                if (lx == 3) c = (c == 0x0F121CFF) ? 0x181C28FF : 0xE0B040FF;
            }
            facade[y * 32 + x] = c;
        }
}
static u32 morton8(int x, int y) {
    return (x & 1) | ((y & 1) << 1) | ((x & 2) << 1) | ((y & 2) << 2) | ((x & 4) << 2) | ((y & 4) << 3);
}
static void uploadTexture(void) {
    C3D_TexInit(&tex, 32, 32, GPU_RGBA8);
    u32 *dst = (u32 *)tex.data;
    for (int ty = 0; ty < 4; ty++)
        for (int tx = 0; tx < 4; tx++)
            for (int y = 0; y < 8; y++)
                for (int x = 0; x < 8; x++)
                    dst[(ty * 4 + tx) * 64 + morton8(x, y)] = facade[(ty * 8 + y) * 32 + tx * 8 + x];
    GSPGPU_FlushDataCache(tex.data, 32 * 32 * 4);
    C3D_TexSetFilter(&tex, GPU_LINEAR, GPU_LINEAR);
    C3D_TexSetWrap(&tex, GPU_REPEAT, GPU_REPEAT);
    C3D_TexBind(0, &tex);
}

static void initGpu(void) {
    C3D_Init(C3D_DEFAULT_CMDBUF_SIZE);
    topTarget = C3D_RenderTargetCreate(240, 400, GPU_RB_RGBA8, GPU_RB_DEPTH24_STENCIL8);
    C3D_RenderTargetSetOutput(topTarget, GFX_TOP, GFX_LEFT, DISPLAY_TRANSFER_FLAGS);

    vshader_dvlb = DVLB_ParseFile((u32 *)shbin_data, sizeof(shbin_data));
    shaderProgramInit(&program);
    shaderProgramSetVsh(&program, &vshader_dvlb->DVLE[0]);
    C3D_BindProgram(&program);
    uLoc_projection = shaderInstanceGetUniformLocation(program.vertexShader, "projection");

    C3D_AttrInfo *ai = C3D_GetAttrInfo();
    AttrInfo_Init(ai);
    AttrInfo_AddLoader(ai, 0, GPU_FLOAT, 3);   /* position */
    AttrInfo_AddLoader(ai, 1, GPU_FLOAT, 2);   /* texcoord */
    AttrInfo_AddLoader(ai, 2, GPU_FLOAT, 3);   /* colour   */

    vbo = (Vtx *)linearAlloc(sizeof(Vtx) * MAXV);
    C3D_BufInfo *bi = C3D_GetBufInfo();
    BufInfo_Init(bi);
    BufInfo_Add(bi, vbo, sizeof(Vtx), 3, 0x210);

    /* stage 0: texture * vertex colour. stage 1: blend toward fog colour using vertex alpha */
    C3D_TexEnv *env = C3D_GetTexEnv(0);
    C3D_TexEnvInit(env);
    C3D_TexEnvSrc(env, C3D_Both, GPU_TEXTURE0, GPU_PRIMARY_COLOR, 0);
    C3D_TexEnvFunc(env, C3D_Both, GPU_MODULATE);

    env = C3D_GetTexEnv(1);
    C3D_TexEnvInit(env);
    C3D_TexEnvSrc(env, C3D_RGB, GPU_PREVIOUS, GPU_CONSTANT, GPU_PRIMARY_COLOR);
    C3D_TexEnvOpRgb(env, 0, 0, GPU_TEVOP_RGB_SRC_ALPHA);
    C3D_TexEnvFunc(env, C3D_RGB, GPU_INTERPOLATE);
    C3D_TexEnvSrc(env, C3D_Alpha, GPU_CONSTANT, 0, 0);
    C3D_TexEnvFunc(env, C3D_Alpha, GPU_REPLACE);
    C3D_TexEnvColor(env, FOG_COLOR);

    C3D_CullFace(GPU_CULL_NONE);
    uploadTexture();
    Mtx_PerspTilt(&projM, C3D_AngleFromDegrees(70.0f), C3D_AspectRatioTop, 0.3f, 450.0f, false);
}

int main(void) {
    gfxInitDefault();
    initWorld();
    buildTexture();
    initGpu();
    buildMap();

    px = (OX + 6) * CX; pz = (ES_J + 1) * CZ;
    yaw = -65.0f * 3.14159265f / 180.0f; pitch = 0;
    u64 last = osGetTime();
    int frame = 0, lastTX = -1, lastTY = -1;
    drawMap();

    while (aptMainLoop()) {
        hidScanInput();
        u32 h = hidKeysHeld(), dn = hidKeysDown();
        if (dn & KEY_START) break;

        u64 now = osGetTime();
        float dt = (now - last) / 1000.0f; last = now;
        if (dt > 0.1f) dt = 0.1f;

        /* look */
        circlePosition cp; hidCircleRead(&cp);
        if (abs(cp.dx) > 15) yaw -= cp.dx / 156.0f * 2.2f * dt;
        if (abs(cp.dy) > 15) pitch += cp.dy / 156.0f * 1.5f * dt;
        if (h & KEY_L) yaw += 1.8f * dt;
        if (h & KEY_R) yaw -= 1.8f * dt;
        if (h & KEY_X) pitch += 1.2f * dt;
        if (h & KEY_B) pitch -= 1.2f * dt;
        if (h & KEY_TOUCH) {
            touchPosition tp; hidTouchRead(&tp);
            if (lastTX >= 0) {
                yaw -= (tp.px - lastTX) * 0.01f;
                pitch -= (tp.py - lastTY) * 0.008f;
            }
            lastTX = tp.px; lastTY = tp.py;
        } else lastTX = lastTY = -1;
        pitch = clampf(pitch, -1.2f, 1.2f);

        /* walk */
        int fx = ((h & KEY_UP) ? 1 : 0) - ((h & KEY_DOWN) ? 1 : 0);
        int sx = ((h & KEY_RIGHT) ? 1 : 0) - ((h & KEY_LEFT) ? 1 : 0);
        int moved = 0;
        if (fx || sx) {
            float sp = ((h & KEY_A) ? 14.0f : 7.0f) * dt;
            float s = sinf(yaw), c = cosf(yaw);
            float dx = (-s * fx + c * sx) * sp, dz = (-c * fx - s * sx) * sp;
            if (!blocked(px + dx, pz)) px += dx;
            if (!blocked(px, pz + dz)) pz += dz;
            px = clampf(px, 0, W - 1); pz = clampf(pz, 0, D - 1);
            moved = 1;
        }

        /* draw */
        Mtx_Identity(&viewM);
        Mtx_RotateX(&viewM, -pitch * VIEW_SIGN, true);
        Mtx_RotateY(&viewM, -yaw * VIEW_SIGN, true);
        Mtx_Multiply(&vpM, &projM, &viewM);

        C3D_FrameBegin(C3D_FRAME_SYNCDRAW);
        C3D_RenderTargetClear(topTarget, C3D_CLEAR_ALL, CLEAR_COLOR, 0);
        C3D_FrameDrawOn(topTarget);
        C3D_FVUnifMtx4x4(GPU_VERTEX_SHADER, uLoc_projection, &vpM);
        renderWorld();
        GSPGPU_FlushDataCache(vbo, sizeof(Vtx) * nv);
        C3D_DrawArrays(GPU_TRIANGLES, 0, nv);
        C3D_FrameEnd(0);

        if ((moved || (h & (KEY_L | KEY_R | KEY_TOUCH))) && ((++frame & 3) == 0)) drawMap();
    }

    linearFree(vbo);
    C3D_Fini();
    gfxExit();
    return 0;
}
