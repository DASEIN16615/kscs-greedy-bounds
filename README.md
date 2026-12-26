# Fixed-Length $k$-SCS Greedy Superstring Lower Bounds ($k = 4, 5$)

This repository contains the complete reproducible artifact bundle for improved lower bounds on the worst-case approximation ratio $\rho_k$ of the Maximum-Overlap Greedy algorithm for fixed-length $k$-SCS under arbitrary tie-breaking:

- **Theorem 1 ($k = 4$)**: $\rho_4 \ge \frac{23}{12} \approx 1.916667$ (improving the Cazaux–Rivals 2018 lower bound $7/4 = 1.75$ within the arbitrary-tie-breaking interval $[23/12, 5/2]$; plus zero-residual-overlap 3-cycle corollary $\rho_4 \ge 19/10$). *(Note: the $\rho_4 \le 2$ upper bound of Kulikov, Savinov, and Sluzhaev, CPM 2015, holds only under a restricted tie-breaking rule prioritizing `aaaa`, whereas the best known upper bound under arbitrary tie-breaking is $\rho_4 \le 5/2$ per Cazaux–Rivals 2018 and Chukhin et al. arXiv:2609.01365v2.)*
- **Theorem 2 ($k = 5$)**: $\rho_5 \ge \frac{39}{20} = 1.950000$ (improving the Cazaux–Rivals 2018 lower bound $9/5 = 1.80$ within $[39/20, 3]$; plus zero-residual-overlap 4-cycle corollary $\rho_5 \ge 33/17$).

Combined with Chukhin et al. ([arXiv:2608.20018v2](https://arxiv.org/abs/2608.20018) / [arXiv:2609.01365v2](https://arxiv.org/abs/2609.01365)) for $k = 3$ and $k \ge 6$, these results complete the refutation of the Cazaux–Rivals (2018) conjecture $\rho_k = 2 - 1/k$ for **every $k \ge 3$**.

> **Status**: Pending human peer review. End-to-end Lean 4 (`v4.14.0`) machine verification (`lake build` + `Audit.lean`), independent brute-force Python verification (`verify.py`), C++ search (`search.cpp`), and LaTeX compilation (`paper.pdf`) have all passed with exit code 0. See `FORMAL_VERIFICATION.md` and `ORIGINALITY_REVIEW.md` for full audit details.

## Repository Structure

- `search.cpp` — Phase 2 C++ multi-cycle exact block-symmetric search engine.
- `verify.py` — Independent from-scratch brute-force Python verifier (replays all $|S_t| - 1$ greedy merges checking global max overlap over all ordered pairs at every step) + 3 negative controls.
- `KSCS/Basic.lean`, `KSCS/TheoremK4.lean`, `KSCS/TheoremK5.lean` — Pure Lean 4 (`v4.14.0`, zero Mathlib dependencies, `-DwarningAsError=true`) end-to-end formalization verifying `S4_nodup`/`S5_nodup`, `wOpt4_commonSuperstring`/`wOpt5_commonSuperstring`, full 3-phase `GreedyReachable (S4 t) g` / `GreedyReachable (S5 t) g`, and asymptotic rational lower bounds `rho4_ge_23_12` / `rho5_ge_39_20`.
- `Audit.lean` — `#check` and `#print axioms` verification script (13/13 audited theorems depend solely on Lean standard axioms).
- `lake-manifest.json` — Pinned zero-dependency Lake manifest.
- `.github/workflows/verify.yml` — Automated CI workflow.
- `FORMAL_VERIFICATION.md` — Line-by-line natural-language vs. Lean signature audit.
- `ORIGINALITY_REVIEW.md` — Novelty check report and literature comparison table.
- `paper.tex` / `paper.pdf` — Academic English manuscript.
- `proof.zh.md` — Accessible Chinese proof walkthrough.
- `LICENSE`, `CITATION.cff` — MIT license and machine-readable citation metadata.
- `records/` & `SHA256SUMS` — Byte-level reproducible logs (`records/lean_audit.log`, `records/verify_log.txt`, `records/verify_records.json`) and complete cryptographic manifest.

## One-Click Reproduction Commands

```bash
# 1. Verify cryptographic integrity of all files
sha256sum -c SHA256SUMS

# 2. Run independent brute-force Python verifier + 3 negative controls
python3 verify.py

# 3. Compile and run C++ multi-cycle search engine
g++ -O3 -std=c++17 search.cpp -o search && ./search

# 4. Build pure Lean 4 (v4.14.0) end-to-end formalization and audit axioms
lake clean && lake build -- -DwarningAsError=true
lake env lean -DwarningAsError=true Audit.lean

# 5. Compile the English academic paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## AI Collaboration Disclosure

This project was executed using a human-coordinated AI-assisted mathematical and formal verification workflow:
- **Human Coordinator**: Set research direction, approved phase gates, and steered the Path A deep exploration into higher cycle counts and open-trail obstructions.
- **AI Assistance**: Conducted the 2026 arXiv literature scan, authored and ran the C++ search engines and independent brute-force Python verifier, authored and compiled the end-to-end pure Lean 4 `v4.14.0` formalization and CI pipeline, and prepared the bilingual manuscripts and audit reports.
- **Verification Responsibility**: All computational and formal proofs were executed and verified locally (`verify.py`, `search.cpp`, `lake build -- -DwarningAsError=true`, `Audit.lean`, `pdflatex`, `sha256sum -c SHA256SUMS`), with complete logs preserved in `records/`.
