# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-271194`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/271194](https://mathoverflow.net/questions/271194) (Conditional reduction assuming Skolem-Mahler-Lech arithmetic progression covering as hypothesis)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_271194.lean`](lean/OMAStatements/S_mo_271194.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_271194.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_271194.main` (`proof`)
- **Proof SHA-256**: `66e85f4c24469bbad8088e682585ae767a418e53af7425188d7cd6cb537793e6`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_271194.lean`)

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

## Scope & Deviations from the Original Problem

- **Scope Audit**: SCOPE CAVEAT: Assumes the Skolem-Mahler-Lech covering theorem as an input hypothesis in OMA.S_mo_271194.main and formalizes the Vandermonde elimination step.
- **Proof Technique Summary**: Matrix-free Vandermonde shift elimination under the SML hypothesis (166 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-271194.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_271194.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
