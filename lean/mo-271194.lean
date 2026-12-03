import OMAStatements.S_mo_271194

-- Problem: Do almost all zeros of a linear recurrence come from scaling or
-- cancellation? (MathOverflow 271194)
-- Proof: Using the given Skolem-Mahler-Lech progression cover s, for each
-- (a, b) in s with b > 0, grouping terms by r_i^b and applying the exponential
-- Vandermonde vanishing lemma shows that the subsum over each r_i^b-fiber
-- vanishes at every n = a + b*k. Hence any zero n = a + b*k with no vanishing
-- nonempty proper subsum forces all r_i^b to coincide with r_j^b != 0, so the
-- projective point [r_i^(n/d)] depends only on (n/d) mod b (< b). For b = 0,
-- n = a so n/d <= a. Thus all such projective points lie in a finite image.
-- Credit: @h1neolzr7f

namespace OMA.Mo271194Proof

open scoped BigOperators LinearAlgebra.Projectivization
open OMA.S_mo_271194

private lemma sum_coeff_pow_eq_zero {S : Finset ℂ} {w : ℂ → ℂ}
    (h : ∀ k : ℕ, ∑ x ∈ S, w x * x ^ k = 0) : ∀ x ∈ S, w x = 0 := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
    intro x hx
    exact absurd hx (Finset.notMem_empty x)
  | insert a s ha ih =>
    have hshift : ∀ k : ℕ, ∑ x ∈ s, (w x * (x - a)) * x ^ k = 0 := by
      intro k
      have h1 := h (k + 1)
      have h0 := h k
      rw [Finset.sum_insert ha] at h1 h0
      have hdiff : (w a * a ^ (k + 1) + ∑ x ∈ s, w x * x ^ (k + 1)) -
          a * (w a * a ^ k + ∑ x ∈ s, w x * x ^ k) = 0 := by
        rw [h1, h0]
        ring
      have hrew : (w a * a ^ (k + 1) + ∑ x ∈ s, w x * x ^ (k + 1)) -
          a * (w a * a ^ k + ∑ x ∈ s, w x * x ^ k) =
          ∑ x ∈ s, (w x * (x - a)) * x ^ k := by
        rw [mul_add, Finset.mul_sum]
        have hsub : (∑ x ∈ s, w x * x ^ (k + 1)) - ∑ x ∈ s, a * (w x * x ^ k) =
            ∑ x ∈ s, (w x * (x - a)) * x ^ k := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
        have hhead : w a * a ^ (k + 1) - a * (w a * a ^ k) = 0 := by ring
        linear_combination hhead + hsub
      rw [← hrew]
      exact hdiff
    have hs : ∀ x ∈ s, w x = 0 := by
      intro x hx
      have hmul : w x * (x - a) = 0 := ih hshift x hx
      have hne : x - a ≠ 0 := sub_ne_zero.mpr fun hxa => ha (hxa ▸ hx)
      exact (mul_eq_zero.mp hmul).resolve_right hne
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · have h0 := h 0
      rw [Finset.sum_insert ha] at h0
      have hsum0 : ∑ y ∈ s, w y * y ^ 0 = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [hs y hy, zero_mul]
      rw [hsum0, add_zero, pow_zero, mul_one] at h0
      exact h0
    · exact hs x hxs

theorem main_proof :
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
  intro t c r _hc _hr j hj s hcov
  let M : Finset ℕ :=
    s.biUnion fun p => if p.2 = 0 then Finset.range (p.1 + 1) else Finset.range p.2
  let pt : ℕ → ℙ ℂ (Fin (t + 1) → ℂ) :=
    fun m => Projectivization.mk ℂ (fun i => r i ^ m)
      (fun h => (pow_ne_zero m hj) (congrFun h j))
  refine (M.finite_toSet.image pt).subset ?_
  rintro P ⟨n, d, hdpos, hdn, hrec, hsub, rfl⟩
  have hn_mem : n ∈ ⋃ p ∈ (s : Set (ℕ × ℕ)), Set.range (fun k : ℕ => p.1 + p.2 * k) := by
    rw [← hcov]
    exact hrec
  rcases Set.mem_iUnion₂.mp hn_mem with ⟨p, hps, k, hk⟩
  by_cases hb : p.2 = 0
  · refine ⟨n / d, ?_, rfl⟩
    simp only [Finset.mem_coe, M, Finset.mem_biUnion]
    refine ⟨p, hps, ?_⟩
    rw [if_pos hb, Finset.mem_range]
    have hn_eq : n = p.1 := by
      rw [← hk, hb]
      ring
    have hle : n / d ≤ n := Nat.div_le_self n d
    omega
  · have hbpos : 0 < p.2 := Nat.pos_of_ne_zero hb
    let R : Fin (t + 1) → ℂ := fun i => r i ^ p.2
    let S : Finset ℂ := Finset.univ.image R
    have hexp : ∀ k' : ℕ,
        ∑ x ∈ S, (∑ i ∈ Finset.univ.filter (fun i => R i = x), c i * r i ^ p.1) * x ^ k' = 0 := by
      intro k'
      have hzero : recurrence c r (p.1 + p.2 * k') = 0 := by
        have hmem : p.1 + p.2 * k' ∈ {n | recurrence c r n = 0} := by
          rw [hcov]
          exact Set.mem_iUnion₂.mpr ⟨p, hps, k', rfl⟩
        exact hmem
      rw [← hzero]
      unfold recurrence
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := S) (g := R)
        (f := fun i => c i * r i ^ (p.1 + p.2 * k'))
        (fun i _ => Finset.mem_image_of_mem R (Finset.mem_univ i))
      rw [← hfib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hRi : r i ^ p.2 = x := (Finset.mem_filter.mp hi).2
      rw [pow_add, pow_mul, hRi]
      ring
    have hfiber_zero := sum_coeff_pow_eq_zero hexp
    let x0 : ℂ := R j
    let A : Finset (Fin (t + 1)) := Finset.univ.filter (fun i => R i = x0)
    have hx0S : x0 ∈ S := Finset.mem_image_of_mem R (Finset.mem_univ j)
    have hA_ne : A.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    have hA_sum : ∑ i ∈ A, c i * (r i ^ (n / d)) ^ d = 0 := by
      have hnd : (n / d) * d = n := Nat.div_mul_cancel hdn
      have hterm : ∑ i ∈ A, c i * (r i ^ (n / d)) ^ d =
          (∑ i ∈ A, c i * r i ^ p.1) * x0 ^ k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hRi : r i ^ p.2 = x0 := (Finset.mem_filter.mp hi).2
        rw [← pow_mul, hnd, ← hk, pow_add, pow_mul, hRi]
        ring
      rw [hterm, hfiber_zero x0 hx0S, zero_mul]
    have hA_univ : A = Finset.univ := by
      by_contra hne
      exact hsub A hA_ne hne hA_sum
    have hall : ∀ i : Fin (t + 1), r i ^ p.2 = r j ^ p.2 := by
      intro i
      have hi : i ∈ A := hA_univ ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    let m := n / d
    let q := m / p.2
    let rem := m % p.2
    refine ⟨rem, ?_, ?_⟩
    · simp only [Finset.mem_coe, M, Finset.mem_biUnion]
      refine ⟨p, hps, ?_⟩
      rw [if_neg hb, Finset.mem_range]
      exact Nat.mod_lt m hbpos
    · dsimp only [pt]
      symm
      rw [Projectivization.mk_eq_mk_iff]
      let u : ℂˣ := Units.mk0 ((r j ^ p.2) ^ q) (pow_ne_zero q (pow_ne_zero p.2 hj))
      refine ⟨u, ?_⟩
      funext i
      change ((r j ^ p.2) ^ q) * r i ^ rem = r i ^ m
      have hdiv : p.2 * q + rem = m := Nat.div_add_mod m p.2
      rw [← hdiv, pow_add, pow_mul, hall i]

end OMA.Mo271194Proof

theorem OMA.solution : type_of% @OMA.S_mo_271194.main :=
  OMA.Mo271194Proof.main_proof
