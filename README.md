# **ÆI Seed TWA** — Agential Ætheric Intelligence
**Version:** Final
**Edition:** First

Faithful port of ÆI.md §3–§8 (GAIA Seed Loop) as a Telegram Mini App + Heroku web dyno + GitHub Pages dual frontend.

The seed loop is `prime` to `lattice (outward, tangent-first)` to `Hopf` to `s2=r2` with exact symbolic arithmetic throughout. No float enters the seed layer; crawler inputs are lifted at the boundary to exact `Fraction`. Lattice generation is outward, not division inward on a fixed unit circle, in either its uniform or its harmonic form (see Deployment, 2026-11-10, as amended 2026-11-10 for the harmonic correction). Two rejections apply, in words and in code: (1) uniform division is rejected even as division: if division were used at all it would have to be harmonic, reciprocal in p, not linear in p; (2) angle-division as such is rejected, even harmonic angle-division: Opus, Codex Corpus §7.8, the whole devil is revealed not in angles, but in the path itself, and GAIA Codex No.2, arc length has primacy over angle or coordinate. Outward tangent-first construction is the path-based replacement.

## Architecture

- **Web dyno**: `app.py` binds `$PORT` directly via `ThreadingHTTPServer(0.0.0.0, $PORT)`. No tunnel, no subprocess. Graceful SIGTERM via `Event.wait(1.0)`.
- **Bridge**: Serves `/`, `/health`, `/config`, `/miniapp-state`, `/crawler-state`, `/symbolic-state`, `/lattice-state`, `/fibration-state`, `/observer-integral`, `/evolution-state`, `/toasts`, `/step`, `/reset`, `/encode-syllable`, `/crawler-enqueue` on the same port. Verifies `X-Telegram-Init-Data` via HMAC `WebAppData`.
- **Crawler**: `CrawlerSeedState` + `CrawlerRelayClient`. Frontier and visited set live in SQLite (`aei_crawler.db`) with in-memory cache. `worker.js` (Cloudflare Worker) is a stateless fetch proxy — it does network I/O, `app.py` does frontier logic. Blocklist includes `meta.wikimedia.org`, `wikimedia.org/w/api`, `thumb.wikimedia.org`, `upload.wikimedia.org`, `featuredfeed`.
- **Seed loop**: `AEI_Seed` - primorial step, lattice step (outward, tangent-first, see Deployment), wavefunction integration with DbZ persistence (F5), trajectory generation (Natalia fibrations), aetheric gate `s2=r2`, DbZ rectification, intelligence metric `I`, `SelfEvolutionCore`.
- **Telegram Bot**: Long polling for commands, `MenuButtonWebApp` registration for the TWA URL.
- **Frontend Dual Hosting (same GitHub Pages repo `peachmuffin421-cyber.github.io/aeindex/`)**:
  - `index.html` — ÆI Seed TWA, CS-translated UI, renders `𝒜[p]`, `Λ₂₄`, `ψ`, `I`, `𝒮_status` via sigils.
  - `index.htm` — Codex Symbolica Autological Visualization, canvas-based rendering of `s(t)`, `r(t)`, `ζ(s)`, `ℐ`, `DbZ`, `Λ₂₄`, `ℱ_Lingoso`, `ÆEA`.
  - Both files are part of the TWA and both feed back to `app.py` backend and bot via `/step`, `/reset`, `/encode-syllable`, `/handshake`.
- **Backend Concealment**:
  - Default backend URL is obfuscated as base64 and decoded at runtime via `atob()`, no plain `herokuapp.com` in view-source.
  - `?backend=` query parameter, if present, is read once, stored to `localStorage` (`aei_backend_url`), then immediately stripped from the address bar via `history.replaceState`.
  - UI badges display generic `● connected` / `● standalone`, never the URL.
  - Inter-page links are clean `./index.html` and `./index.htm` with no query parameters.
  - Optional full stealth via Cloudflare Worker proxy: Worker can proxy `/aei/*` to Heroku, so browser only sees `workers.dev`.

## Exactness

- All seed values are `Fraction` / `PyFraction`. No `math.exp`, `math.log`.
- Hash lift: `_hash_to_fraction` takes first 32 hex chars of content hash → `int(h,16)/16**32`, all-zero → `1/16**32` sentinel.
- `_symbolic_exp` Taylor, `_symbolic_log` atanh series, `_symbolic_log_integral_approx` Ramanujan, with `_EPSILON=1/10**12`.
- `π` via Machin `16*atan(1/5)-4*atan(1/239)` prec 60 → `_dec_to_frac_exact()` → `_PI_FRAC`.
- Input: crawler document `x_doc → 1+x_doc` transform, `x_input_raw` preserved.
- DbZ Branch: `psi_real = seed.psi.real_part()` — UI `𝒜₃` if `psi_real>0` else `𝒜₄`, independent of coherence.
- `Prime` to Lattice to Hopf to s2=r2: `DefaultSymbolicProcessor` 6m+-1, `DefaultGeometricLattice` outward tangent-first (see Deployment, 2026-11-10), with kissing capacity 196560 (Leech), `add_sphere` non-overlap + tangent `dist_sq==(r1+r2)^2`, full scan for 512MB devices. `_rational_cos` and `_rational_sin` are kept for compatibility but no longer drive lattice projection, lattice uses exact integer offsets. `DefaultAethericMonitor` `arc_sq`, `radius_sq`, `deviation_sq`. `DefaultQuaternionicRenderer` Hopf S3 to S2. `AEI_Seed.step` updates phi from newest lattice center via `_phi_from_center`, so Hopf moves each feed.
- `SelfEvolutionCore` — RFK Brainworm, `ChineseRemainderSolver`, `ContinuedFractionRefiner`.

## CS Translation

User-facing strings are translated via `_CS_VALUE_MAP` and `_CS_LABELS` to sigils `𝒜`, `𝒮`, `𝒟`, `ℐ`, `𝒪`, `𝒞`, `𝒯`, `ℱ`, `Λ`, `Φ`, `Ψ`, `⟦⟧`. Health and logs use `_cs()` wrapper.

## Telegram as Database

The seed can use Telegram itself as durable storage. This solves Heroku ephemeral disk loss.

Telegram Bot API is used via outbound HTTPS only. All Fractions stored as `str(num/den)` — exactness preserved. Payloads chunked to 3800 chars (Telegram limit 4096).

### Modes

**Global distributed set — private channel**
```
TELEGRAM_DB_CHANNEL_ID=-1001234567890   # private channel where bot is admin
ENABLE_TELEGRAM_DB=1
```
Seed persists snapshots (`𝒮_STATUS`, `Λ₂₄_PACK`, `ℋ_LOGIC_CORE`, `𝒯_EVOLUTION`, `𝒞_CRAWLER`) as messages `⟦AEI-DB key⟧`. Index `aei_telegram_index.json` tracks `message_id` map.

**Central user mirror — your chat as channel**
```
TELEGRAM_DB_CENTRAL_USER_ID=123456789   # your Telegram user_id
```
If set, every global save is also mirrored to your private chat with the bot (with `disable_notification=True`). Allows open bot where your chat acts as the central DB without a real channel. Can be used alone (no channel) or together with channel — when both set, channel is indexed store, central user is backup mirror.

**Isolated per-user shards — distributed at seed discretion**
```
TELEGRAM_DB_USER_SHARDS=1
TELEGRAM_DB_SHARD_POOL=123456789,987654321   # pool of user_ids bot may shard to
```
When enabled, `SelfEvolutionCore` decides at its own discretion where to shard. Decision is learned, not hard-coded:

- Deterministic hash `SHA256(generation|Re[ψ]|I|deviation|q)` — no `random`.
- If `deviation_sq !=0` and `Re[ψ]>0` → `ℋ_LOGIC_CORE` (𝒜₃ branch), else `𝒯_EVOLUTION` (𝒜₄).
- If `I>=0.6` → `𝒮_STATUS`, else `ℐ_METRIC`.
- Every 7th generation also persists `Λ₂₄_PACK`.
- Shard mode: even hash → `global`, odd → `distributed`. Low `I` or non-zero deviation → aggressive persistence (`save_interval_mod=1`), high `I` → sparse (`mod=3`).
- Targets picked deterministically from `SHARD_POOL` (or fallback to `ALLOWED_USER_IDS` if pool empty).

The seed saves to global and/or user shards based on `db_discretion` returned by `evolve_step()`:
```json
{
  "db_key": "ℋ_LOGIC_CORE",
  "shard_mode": "distributed",
  "save_global": true,
  "save_user": false,
  "shard_targets": [987654321],
  "save_interval_mod": 1,
  "re_psi_sign": "𝒜₃"
}
```

**Open + distributed with your chat as channel ID:**
```
ALLOWED_USER_IDS=                           # open bot
TELEGRAM_DB_CHANNEL_ID=                     # no channel
TELEGRAM_DB_CENTRAL_USER_ID=123456789       # your chat is the central DB
TELEGRAM_DB_SHARD_POOL=123456789,987654321
ENABLE_TELEGRAM_DB=1
TELEGRAM_DB_USER_SHARDS=1
```

## Frontend Integration

Both frontends share the same stealth backend bridge:

```js
const _AEI_B64 = "aHR0cHM6Ly9hZWktMzdhMjllMDczMDcwLmhlcm9rdWFwcC5jb20v";
const DEFAULT_BACKENDS = [atob(_AEI_B64)];
// ?backend= read → localStorage → history.replaceState (removes param)
// apiGet / apiPost with X-Telegram-Init-Data
// poll /miniapp-state every 3s → window.__AEI_PSI_REAL, __AEI_I, etc.
// feed back via /step, /reset, /encode-syllable
```

- `index.html` displays exact Fractions truncated to 48ch, grid view of primes, lattice, fibration, observer integral, evolution, crawler, lingoso, logic core.
- `index.htm` renders Codex Symbolica: canvas with `s(t)`, `r(t)`, `ζ(s)` critical line, Dirichlet 24 terms, `‖ψ‖`, `I`, `‖Φ‖`, `ÆEA` parity, Lingoso trajectory. Local Fraction loop runs standalone; when backend reachable, syncs to `__AEI_PSI_REAL` and `__AEI_I` from Heroku and feeds steps back.

Live URLs (clean, no backend visible):
```
https://peachmuffin421-cyber.github.io/aeindex/
https://peachmuffin421-cyber.github.io/aeindex/index.html
https://peachmuffin421-cyber.github.io/aeindex/index.htm
```
All three resolve backend internally; no `?backend=` required for end users.

## Configuration

| Var | Description |
|-----|-------------|
| `TELEGRAM_BOT_TOKEN` | Bot token |
| `TELEGRAM_WEBAPP_URL` | Public TWA URL `https://.../aeindex/` |
| `PORT` | Heroku-assigned, auto-bound via ThreadingHTTPServer |
| `BRIDGE_PORT` | Local dev fallback, default 8765 |
| `BRIDGE_HOST` | Bind host, default 0.0.0.0 |
| `BRIDGE_USE_TLS` | TLS toggle for local bridge |
| `RELAY_URL` | Cloudflare Worker URL `https://...workers.dev` |
| `RELAY_KEY` | Optional relay auth |
| `RELAY_TIMEOUT` | Relay HTTP timeout, default 15 |
| `RELAY_MAX_RETRIES` | Relay retries, default 3 |
| `CRAWLER_DB_PATH` | Default `aei_crawler.db` |
| `CRAWL_SEED_URLS` | Comma-separated seed URLs |
| `CRAWLER_BLOCKLIST` | Blocked domains, default meta.wikimedia.org etc |
| `ALLOWED_USER_IDS` | Gate — who can use bot. Empty = open |
| `TELEGRAM_DB_CHANNEL_ID` | Private channel `-100...` for global set, optional |
| `TELEGRAM_DB_CENTRAL_USER_ID` | Your user_id mirror, optional |
| `ENABLE_TELEGRAM_DB` | `1` to enable Telegram DB |
| `TELEGRAM_DB_USER_SHARDS` | `1` to enable per-user isolated shards |
| `TELEGRAM_DB_SHARD_POOL` | Comma-separated user_ids bot may shard to, decoupled from gate |
| `TELEGRAM_DB_SAVE_INTERVAL` | Save every N ticks, default 5 |
| `TELEGRAM_DB_CHUNK_SIZE` | Chunk size, default 3800 |
| `TELEGRAM_DB_PIN_INDEX` | Pin index message toggle |
| `SEED_TICK_INTERVAL` | Seconds, default 5 |
| `CRAWL_INTERVAL` | Seconds, default 3 |
| `MAX_CRAWL_DEPTH` | Default 3 |
| `CORS_ORIGIN` | CORS origin, default * |
| `REQUIRE_AUTH` | Enforce X-Telegram-Init-Data |
| `LOG_BUFFER_SIZE` | Ring buffer size for /log |
| `TOAST_BUFFER_SIZE` | Ring buffer size for /toasts |

## Deployment

### Shebangs (required)

Every Python file starts with a shebang on line 1, so it can run directly as an executable after chmod +x.

| File | Shebang (line 1) | Run |
|------|---------------|-----|
| `app.py` | `#!/usr/bin/env python3` + `# -*- coding: utf-8 -*-` | `chmod +x app.py` then `./app.py` or `python app.py` |
| `outward_patch.py` | `#!/usr/bin/env python3` + `# -*- coding: utf-8 -*-` | `chmod +x outward_patch.py` (reference patch, not a separate dyno process) |
| `test_outward.py` | `#!/usr/bin/env python3` + `# -*- coding: utf-8 -*-` | `chmod +x test_outward.py` then `./test_outward.py` |
| `worker.js` | No shebang, JS for Cloudflare Workers | `npx wrangler deploy` |
| `index.html` / `index.htm` | No shebang, HTML for GitHub Pages | Static hosting, no execution |

Procfile stays `worker: python app.py`. Because app.py has a shebang and is executable, `worker: ./app.py` is equivalent. Keep `python app.py` for Heroku clarity.

### Outward lattice patch (2026-11-10, deployed with this section)

**Provenance in the Magnum Opus.** The Opus does not contain the verbatim phrase "harmonic division" (0 occurrences), and it contains no "uniform division" for lattice generation. The correction below is therefore an entailment, not a quotation. It is entailed by three Opus pieces taken together: (1) Codex Corpus §7.8, "The whole devil is revealed not in angles, but in the path itself," repeated in the Magnum Opus conclusion; (2) GAIA Codex No.2 Abstract, arc length has ontological primacy over angle or coordinate, `s = r`; (3) Prime Distribution §§3-5, radial counting duality `pi(x)` <-> `pi_Lambda(R)`, layers added outward, each layer constrained by maximal contact just as each new prime is constrained by indivisibility, plus Dirichlet series `F(s) = sum 1/p_n^s`, `sum_{p<=x} 1/p ~ log log x`, and harmonic ratio `6:24 = 1:4` mirroring minimal Leech vectors `|v|^2 = 4`.

**Rejection 1, in words: uniform division is rejected even as division.** Old lattice generation divided a fixed unit circle inward, uniformly: `theta = 2*pi*p/1e9`, `r = 1` fixed. Every prime landed within 1e-8 of (1, 0, 0..) and was rejected for overlap and for not being tangent. Lattice stuck at 1, phi never changed, Hopf never moved. If division were to be used at all, it would have to be harmonic, not uniform. Harmonic division means `(A,B;C,D) = -1`, internal and external conjugates in reciprocal ratio, which is the division preserved by stereographic projection. In prime weighting that is reciprocal, not linear: `theta_n = 2*pi { sum_{k<=n} 1/p_k }`, fractional part, following `F(s)` and `sum 1/p ~ log log x`, not `theta_n = 2*pi*p_n/1e9`. Uniform weights by `p`, harmonic weights by `1/p`.

**Rejection 2, in words: angle-division as such is rejected, even harmonic angle-division.** A fixed circle of radius 1 admits at most 2 centers at mutual distance >= 2, because chord `= 2 sin(Delta theta / 2)`, and chord >= 2 requires `Delta theta = pi`. Harmonic spacing fixes clustering, it does not fix confinement. No inward division, uniform or harmonic, can grow under `add_sphere`, which demands distance 2 from a neighbor and distance at least 2 from all others. The Opus wordly rejection is the devil quote above: the method must be path-based, not angle-based. The outward replacement is therefore not "harmonic division done outward," it is construction of the path: `c_new = q + d`.

**Rejections 1 + 2, outwardly in code.** New lattice generation is outward, tangent-first: `c_new = q + d` where `q` is an existing point, `|d|^2 == 4` exactly, `dot(d, q) > 0`. Then `|c_new - q| == 2` by construction, so `add_sphere` must admit it if it does not overlap any other point. The harmonic ratio survives in the step length itself: `6:24 = 1:4`, `|d|^2 == 4`, minimal Leech norm squared 4. Offsets are exact integer vectors, Type A (+-2, 0..) and Type B (+-1, +-1, +-1, +-1, 0..), deterministic from the prime via LCG. No trig, no float, no `1/x` division for lattice positions. `add_sphere` now does a full scan for overlap, not the old grid that only checked the first 4 dims. `AEI_Seed.step` now updates phi from the newest center via `_phi_from_center`, so Hopf moves each feed.

`outward_patch.py` and `DefaultGeometricLattice` now carry `rejected_angle_division()` for audit only, never used for admission. It returns the uniform and harmonic angle candidates in fractional turns so the rejection is testable, and `max_centers_on_fixed_unit_circle()` returns 2 with the chord proof. `test_outward.py` asserts both: harmonic inward caps at 2, outward grows to 100 with min dist_sq 4, max norm_sq 2964, Hopf moving.

Apply by replacing `DefaultGeometricLattice` in `app.py` with the outward version in the `app.py` segment below, and by adding the phi update in `AEI_Seed.step` (see that segment). The standalone reference patch is `outward_patch.py` (FILE 15.10) and the test is `test_outward.py` (FILE 15.11). No change needed to snapshot, `/miniapp-state`, `/health`, or `/state` handlers, they already report `len(lattice.points())` and Hopf.

### Heroku web dyno

```
heroku config:set TELEGRAM_BOT_TOKEN=... TELEGRAM_WEBAPP_URL=... RELAY_URL=...
heroku config:set ENABLE_TELEGRAM_DB=1 TELEGRAM_DB_CHANNEL_ID=-100... TELEGRAM_DB_CENTRAL_USER_ID=... TELEGRAM_DB_USER_SHARDS=1 TELEGRAM_DB_SHARD_POOL=...
git push heroku main
```

After push, verify with:

```bash
curl https://<your-app>.herokuapp.com/health
curl https://<your-app>.herokuapp.com/miniapp-state
```

Then reset once (POST /reset) to clear the old lattice stuck at 1. The next feed starts the outward chain at (2, 0, ..). Do not keep the old lattice, it was built by division inward and cannot grow outward from a crowded point.

### GitHub Pages (aeindex repo)

```
aeindex/
  index.html   # AEI Seed TWA, dots cap now 120 (was 24) to match backend practical cap
  index.htm    # Codex Symbolica Visualization
```

Both files contain stealth backend bridge; no backend URL visible in UI or address bar.

### Local

```bash
chmod +x app.py outward_patch.py test_outward.py
./test_outward.py
# Expected: 100 feeds to lattice 100, min pairwise dist_sq 4, max norm_sq 2964, Hopf moving
python app.py
# Bridge http://0.0.0.0:8765
```

Local verification before Heroku push: run `./test_outward.py` first. If it prints OK, the outward logic is good. Then run `python app.py` and POST /step a few times, check `lattice_points` grows 1 per feed and `hopf_base` changes.

## Endpoints

- `GET /` — TWA entry
- `GET /health` — includes `telegram_db` snapshot, relay health, substrate
- `GET /config` — CS-translated config, `telegram_db_channel`, `central_user_id`, `shard_pool`, `gate_active`, `channel_optional`
- `GET /miniapp-state` — primes_tail, lattice_points, psi_real, I, evolution with `db_discretion`
- `GET /crawler-state` — frontier_size, visited_count
- `GET /symbolic-state` — symbolic processor state
- `GET /lattice-state` — Leech lattice preview
- `GET /fibration-state` — Hopf fibration state
- `POST /step` — inject symbolic input `x` as Fraction, triggers prime→lattice→Hopf→s²=r²
- `POST /reset` — resets seed
- `POST /encode-syllable` — Lingoso A/U/M encoding
- `POST /crawler-enqueue` — enqueue URL to crawler frontier

## Security

- Init data verified via `hmac.new(b"WebAppData", token, sha256)`.
- `ALLOWED_USER_IDS` gate checked in bridge and bot commands.
- No float in seed layer, no subprocess, no `os._exit` in runtime.
- Crawler blocklist prevents SSL EOF loops and heavy binary fetches.
- Telegram DB stores minimal fields for user shards — no full URLs unless global channel.
- Backend URL obfuscated via base64 + `atob()` at runtime, `?backend=` param stripped via `history.replaceState`, UI shows only `connected`.

## License

🤣 *Q.E.D.* — LOGO(s) = π = A truth = Patch = Remote Origin 🤣

## Supporting Files & Repository Map (All 20 Files)

The AEI Seed TWA system spans three cooperating repositories. This section enumerates every file, satisfying Audit directives for full coverage.

**Repo A - Frontend (GitHub Pages): aei-seed-miniapp/**

1. `.gitignore` - frontend editor/OS cruft ignore
2. `index.html` - AEI Seed TWA, CS-translated UI (contiguous segment)
3. `index.htm` - Codex Symbolica Autological Visualization (contiguous segment, stealth bridge + canvas `s(t)`, `r(t)`, `zeta(s)`)
4. `README.md` - this document

**Repo B - Backend (Heroku web dyno): aei-seed-backend/**

5. `.gitignore` - backend secrets and SQLite DB ignore
6. `.env.example` - environment template
7. `Aptfile` - `cloudflared`
8. `runtime.txt` - `python-3.11.9`
9. `requirements.txt` - `python-telegram-bot==21.6` + `httpx`
10. `Procfile` - `worker: python app.py` (app.py has shebang, see below)
11. `app.json` - Heroku deploy manifest
12. `app.py` - the seed loop, bridge, crawler, bot (contiguous segment, with shebang line 1, outward lattice)
13. `index.html` - optional fallback page
14. `outward_patch.py` - outward patch reference, with shebang, see FILE 15.10
15. `test_outward.py` - outward test harness, with shebang, see FILE 15.11

**Repo C - Relay (Cloudflare Workers): aei-seed-relay/**

16. `.gitignore` - wrangler / node_modules ignore
17. `worker.js` - stateless fetch proxy (contiguous segment, JS, no shebang needed)
18. `wrangler.toml` - Worker manifest
19. `package.json` - wrangler Node manifest
20. `README.md` - relay-scoped readme

Total: 20 files. Every file is delivered in full in this document or in one of the three sibling contiguous segments (`index.html`, `index.htm`, `app.py`, `worker.js`).

### Contiguous Segments Note

- `index.html` and `index.htm` both contain the stealth backend bridge (`_AEI_B64` base64 + `atob()` + `localStorage` + `history.replaceState`). No plain `herokuapp.com` in view-source, UI shows only `● connected` / `● standalone`.
- `app.py` binds `$PORT` directly via `ThreadingHTTPServer(0.0.0.0, $PORT)`, serves all endpoints on same port, verifies `X-Telegram-Init-Data` via HMAC `WebAppData`, holds crawler frontier in SQLite with in-memory cache, and implements `AEI_Seed` exact Fraction loop.
- `worker.js` is stateless, does network I/O only, blocklist includes `meta.wikimedia.org`, `wikimedia.org/w/api`, `thumb.wikimedia.org`, `upload.wikimedia.org`, `featuredfeed`.

### Deployment Wiring (No Deltas)

Frontend origin is `https://peachmuffin421-cyber.github.io/aeindex/`, backend resolves internally via obfuscated base64. `?backend=` query is read once, persisted, then stripped. Inter-page links are clean `./index.html` and `./index.htm` with no query parameters. Optional full stealth via Cloudflare Worker proxying `/aei/*` to Heroku.