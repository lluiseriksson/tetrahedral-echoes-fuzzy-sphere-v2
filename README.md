# Tetrahedral Echoes on the Fuzzy Sphere (v2)

Verification artifacts, standalone zero-Mathlib Lean 4.36.0 formalization, AST-audited zero-float exact SymPy test suite, separated deterministic numerical campaign, and vector figure generation for:

- **Manuscript:** *Tetrahedral Echoes on the Fuzzy Sphere* (v2)
- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **AIRR Record:** `ARR-2026-32DEQJM8W59JXSQT` — https://airr.science/papers/ARR-2026-32DEQJM8W59JXSQT/

## Verification Layers

1. **Standalone zero-Mathlib Lean 4.36.0** (`lean/TetrahedralEchoes.lean`, audited by `lean/AuditAxioms.lean`):
   ```bash
   cd lean
   lean -DwarningAsError=true -o TetrahedralEchoes.olean TetrahedralEchoes.lean
   LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
   ```
   36 audited declarations, 0 `sorry`, 0 warnings, 0 `native_decide`, 0 custom axioms.

2. **AST-audited zero-float exact SymPy verification** (`src/verify_zero_float.py`, `tests/test_zero_float.py`):
   ```bash
   pytest -v -W error tests/test_zero_float.py
   ```

3. **Separated deterministic numerical campaign & vector figures**:
   ```bash
   python3 src/verify_numerical.py
   python3 src/generate_figures.py
   ```
