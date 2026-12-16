# Univalent Bloch Constant Upper Bound: C_57c < 328134001941/500000000000 = 0.656268003882

Standalone AST-zero-float exact rational quadtree and Rouche certificate establishing

  rho(D) <= 2000000000071 / 2000000000000 = 1 + 3.55e-11

for Gupta's unchanged 5-arc domain [GuptaC57c2026], combined with the certified
conformal radius lower bound r(D, 0) > 1.52376772007942 (independently verified by
[Kaw2026-57c] and [NW2026-57c]), yielding

  C_57c <= rho(D) / r(D, 0) < 328134001941 / 500000000000 = 0.656268003882,

strictly improving on [NW2026-57c] (< 0.65626800389, unrounded 0.65626800388439).

## Verification

```bash
python3 -W error verify_c57c.py
```

- Pure Python stdlib (`int` + `Fraction`), 0 AST float violations.
- Certifies all 116 unique arc boundary witnesses purely rationally via Rouche's
  theorem on F(w) = Phi_R(w^3) over |w - w_0| <= 10^-14 (zero Arb, zero floats).
- Checks exact disjoint dyadic tiling of [0, 8]^2 by 2,350 leaves (max depth 43).
- Rejects 6/6 planted-error negative controls.
- Runtime: ~0.82s, peak RSS ~23.0 MB.
- `c57c_cover.json` SHA-256: `f73a5cbfb614026757607941edad88948c573c3f875d7262e78029cfe4494e9c`.
