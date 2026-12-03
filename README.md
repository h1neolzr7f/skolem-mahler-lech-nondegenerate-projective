# Formally Verified Finiteness of Non-Degenerate Projective Zero-Divisor Points of Algebraic Linear Recurrences

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/skolem-mahler-lech-nondegenerate-projective/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/skolem-mahler-lech-nondegenerate-projective/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774180.svg)](https://doi.org/10.5281/zenodo.24774180)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X)), `Jasm1ne` ([ORCID 0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 271194](https://mathoverflow.net/questions/271194) (posed by `joro` on 2017-06-01; formalized in Lean 4 as `OMA.S_mo_271194.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_271194.lean`](lean/OMAStatements/S_mo_271194.lean) (third-party frozen statement by `lefttosolve2/open-math-agents benchmark`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ (t : ℕ) (c r : Fin (t + 1) → ℂ)
      (_hc : ∀ i, IsAlgebraic ℚ (c i)) (_hr : ∀ i, IsAlgebraic ℚ (r i))
      (j : Fin (t + 1)) (hj : r j ≠ 0)
      (s : Finset (ℕ × ℕ)),
      {n | recurrence c r n = 0} =
        ⋃ p ∈ (s : Set (ℕ × ℕ)), Set.range (fun k : ℕ => p.1 + p.2 * k) →
      Set.Finite {P : ℙ ℂ (Fin (t + 1) → ℂ) |
        ∃ n d : ℕ, 0 < d ∧ d ∣ n ∧ recurrence c r n = 0 ∧
          (∀ A : Finset (Fin (t + 1)), A.Nonempty → A ≠ Finset.univ →
            ∑ i ∈ A, c i * (r i ^ (n / d)) ^ d ≠ 0) ∧
          P = Projectivization.mk ℂ (fun i => r i ^ (n / d))
            (fun h => (pow_ne_zero _ hj) (congrFun h j))} := by
  sorry
```

## Main Result

We formally prove `OMA.S_mo_271194.main` (`OMA.solution`) in Lean 4, resolving MathOverflow Question 271194 (*"Do almost all zeros of linear recurrence come from scaling or cancellation?"*):

- **Setting:** Given $t \in \mathbb{N}$, algebraic coefficients and characteristic roots $c, r : \mathrm{Fin}(t+1) \to \mathbb{C}$ with at least one nonzero root $r_j \neq 0$, consider the exponential-form linear recurrence $a(n) = \sum_{i=0}^{t} c_i r_i^n$ whose zero set admits a finite Skolem–Mahler–Lech arithmetic-progression cover $s \in \mathrm{Finset}(\mathbb{N} \times \mathbb{N})$ (where $b = 0$ encodes an isolated zero $n = a_0$).
- **Theorem (`OMA.Mo271194Proof.main_proof` / `OMA.solution`):** The set $\mathcal{P}_{\mathrm{nd}}$ of projective zero-divisor points
  $$P_d = \bigl[r_0^{n/d} : \dots : r_t^{n/d}\bigr] \in \mathbb{P}(\mathbb{C}^{t+1})$$
  arising from all pairs $(n, d)$ with $d > 0$, $d \mid n$, $a(n) = 0$, and **no vanishing nonempty proper subsum** among $\{c_i (r_i^{n/d})^d\}_{i=0}^t$ is **finite**.
- **Scaling-vs-Cancellation Dichotomy & Explicit Finite Image:** Using a matrix-free exponential Vandermonde vanishing lemma (`sum_coeff_pow_eq_zero`) proved by `Finset` induction via the shift operator $(k+1) - a\cdot(k)$ (valid even when $0 \in S$), fiberwise grouping by $R(i) = r_i^b$ on any infinite progression $(a_0, b) \in s$ ($b > 0$) proves that every $r_i^b$-fiber subsum vanishes identically. Hence any non-degenerate zero forces $r_i^b = r_j^b \neq 0$ for all $i$ (so every ratio $r_i/r_j$ is a $b$-th root of unity), reducing $P_d$ by projective scaling to $\mathrm{pt}((n/d) \bmod b)$ with $(n/d) \bmod b < b$; isolated zeros ($b = 0$) satisfy $n/d \le a_0$. Thus $\mathcal{P}_{\mathrm{nd}} \subseteq \mathrm{pt}(M)$ for the explicit finite index set
  $$M = \bigcup_{(a_0, b) \in s} \begin{cases} \{0, \dots, a_0\} & \text{if } b = 0, \\ \{0, \dots, b - 1\} & \text{if } b > 0. \end{cases}$$
- **Kernel Hygiene:** `lean/mo-271194.lean` ($166$ lines, $7{,}190$ bytes, $3$ theorems/lemmas, $0$ definitions/instances; SHA-256 `66e85f4c24469bbad8088e682585ae767a418e53af7425188d7cd6cb537793e6`), zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only.

## Independent Reproduction (< 2 seconds)

```bash
# 1. Independently verify Lean hygiene, matrix-free Vandermonde shift elimination,
#    and 7 concrete algebraic recurrence families (306 zeros, 1,679 (n, d) pairs)
python3 scripts/01_verify_artifact.py lean/mo-271194.lean lean/OMAStatements/S_mo_271194.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_271194
lake env lean mo-271194.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: SCOPE CAVEAT: Assumes the Skolem-Mahler-Lech covering theorem as an input hypothesis in OMA.S_mo_271194.main and formalizes the Vandermonde elimination step.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_271194.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-271194.lean`, `lean/OMAStatements/S_mo_271194.lean` | Self-contained Lean 4.33.1 proof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only exact $\mathbb{Q}(\zeta_3)$ Python verifier |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Crossref / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
