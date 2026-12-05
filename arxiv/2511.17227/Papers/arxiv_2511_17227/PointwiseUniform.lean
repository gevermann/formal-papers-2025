module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17227.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Uniformity of Inner Product Gadgets and Density Restoration

Formalization of the first two deferred proofs in `contents/appendix.tex` of arXiv:2511.17227:
- **Lemma 2.9 (`lem:pointwise_uniform`, [GLMWZ16, Lemma 13])**: If independent `X, Y ∈ Λ^J`
  (`Λ = {0, 1}^b`, `b ≥ 20 log₂ n`, `n ≥ 2`) are `δ_X`-dense and `δ_Y`-dense with
  `δ_X + δ_Y ≥ 1.4`, then `|𝒟_{G^J(X, Y)}(z) - 2^{-|J|}| ≤ n^{-2} · 2^{-|J|}` for all
  `z ∈ {0, 1}^J`.
- **Proposition 4.3 (`prop:restore_density`, [CFKMP19, Proposition 11])**: Conditioning a
  distribution `X` on a maximal density-violating subset `I ⊆ J` at a heavy value `α ∈ Λ^I`
  restores `δ`-density on `J \ I`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset

/-! ### Elementary subset-sum and Hadamard norm inequalities -/

/-- Exact binomial sum `∑_{I ⊆ J, I ≠ ∅} r^{|I|} = (1 + r)^{|J|} - 1`. -/
theorem sum_powerset_nonempty_pow {ι : Type*} (J : Finset ι) (r : ℝ) :
    ∑ I ∈ J.powerset.filter Finset.Nonempty, r ^ I.card = (1 + r) ^ J.card - 1 := by
  classical
  have hall : ∑ I ∈ J.powerset, r ^ I.card = (1 + r) ^ J.card := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image,
        Finset.card_insert_of_notMem ha, pow_succ']
      · have hcard : ∀ I ∈ s.powerset, (insert a I).card = I.card + 1 := fun I hI =>
          Finset.card_insert_of_notMem fun hmem => ha (Finset.mem_powerset.mp hI hmem)
        have himg : ∑ I ∈ s.powerset, r ^ (insert a I).card = r * ∑ I ∈ s.powerset, r ^ I.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I hI => by rw [hcard I hI, pow_succ']
        rw [himg, ih]; ring
      · intro A hA B hB h
        have haA : a ∉ A := fun hm => ha (Finset.mem_powerset.mp hA hm)
        have haB : a ∉ B := fun hm => ha (Finset.mem_powerset.mp hB hm)
        have := congrArg (fun t => t.erase a) h
        simpa [Finset.erase_insert haA, Finset.erase_insert haB] using this
      · refine Finset.disjoint_left.mpr fun T hT1 hT2 => ?_
        obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hT2
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a I))
  have hsplit : ∑ I ∈ J.powerset, r ^ I.card =
      1 + ∑ I ∈ J.powerset.filter Finset.Nonempty, r ^ I.card := by
    rw [← Finset.sum_filter_add_sum_filter_not J.powerset Finset.Nonempty (fun I => r ^ I.card),
      add_comm]
    congr 1
    have hfilt : J.powerset.filter (fun I => ¬I.Nonempty) = {∅} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset J, h⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero]
  linarith

/-- Elementary bound `(1 + x)^k - 1 ≤ 2 k x` whenever `0 ≤ x` and `k x ≤ 1/2`. -/
theorem one_add_pow_sub_one_le {k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hkx : (k : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ k - 1 ≤ 2 * (k : ℝ) * x := by
  have h1 : (1 + x) ^ k ≤ Real.exp ((k : ℝ) * x) := by
    calc (1 + x) ^ k ≤ (Real.exp x) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
      _ = Real.exp ((k : ℝ) * x) := by rw [← Real.exp_nat_mul]
  have h2 : Real.exp ((k : ℝ) * x) ≤ 1 + 2 * ((k : ℝ) * x) := by
    have hle := Real.exp_bound (x := (k : ℝ) * x) (n := 2)
      (by rw [abs_of_nonneg (by positivity)]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hle
    have habs := (abs_le.mp hle).2
    have hnn : 0 ≤ (k : ℝ) * x := by positivity
    rw [abs_of_nonneg hnn] at habs
    have hsq : ((k : ℝ) * x) ^ 2 * (3 / 4 : ℝ) ≤ (k : ℝ) * x := by nlinarith
    norm_num at habs
    linarith
  linarith

/-- Bilinear Hadamard bound: for any real functions `p, q : (I → BitString b) → ℝ`,
`|∑ α β, p α * q β * (-1)^{⟨α, β⟩}| ≤ 2^{b |I| / 2} · √(∑ α, p α²) · √(∑ β, q β²)`. -/
theorem abs_sum_ipGadget_hadamard_le {ι : Type*} [DecidableEq ι] {b : ℕ} (I : Finset ι)
    (p q : (I → BitString b) → ℝ) :
    |∑ α : I → BitString b, ∑ β : I → BitString b,
        p α * q β * ∏ i : I, signVal (ipGadget (α i) (β i))| ≤
      (2 : ℝ) ^ (((b : ℝ) * (I.card : ℝ)) / 2) *
        √(∑ α : I → BitString b, p α ^ 2) * √(∑ β : I → BitString b, q β ^ 2) := by
  let Hq (α : I → BitString b) : ℝ :=
    ∑ β : I → BitString b, q β * ∏ i : I, signVal (ipGadget (α i) (β i))
  have hrew : (∑ α : I → BitString b, ∑ β : I → BitString b,
        p α * q β * ∏ i : I, signVal (ipGadget (α i) (β i))) =
      ∑ α : I → BitString b, p α * Hq α := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  -- Compute `∑ α, (Hq α)² = 2^{b |I|} ∑ β, (q β)²` by orthogonality of `(-1)^⟨α, β ⊕ β'⟩`.
  have hparseval : ∑ α : I → BitString b, Hq α ^ 2 =
      (2 : ℝ) ^ (b * I.card) * ∑ β : I → BitString b, q β ^ 2 := by
    calc ∑ α : I → BitString b, Hq α ^ 2
        = ∑ α : I → BitString b, ∑ β : I → BitString b, ∑ β' : I → BitString b,
            (q β * ∏ i : I, signVal (ipGadget (α i) (β i))) *
            (q β' * ∏ i : I, signVal (ipGadget (α i) (β' i))) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => Finset.mul_sum _ _ _
      _ = ∑ β : I → BitString b, ∑ α : I → BitString b, ∑ β' : I → BitString b,
            (q β * ∏ i : I, signVal (ipGadget (α i) (β i))) *
            (q β' * ∏ i : I, signVal (ipGadget (α i) (β' i))) := Finset.sum_comm
      _ = ∑ β : I → BitString b, ∑ β' : I → BitString b,
          ∑ α : I → BitString b,
            (q β * ∏ i : I, signVal (ipGadget (α i) (β i))) *
            (q β' * ∏ i : I, signVal (ipGadget (α i) (β' i))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ β : I → BitString b, ∑ β' : I → BitString b,
            q β * q β' * ∑ α : I → BitString b,
              ∏ i : I, signVal (ipGadget (β i + β' i) (α i)) := by
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hprod : (∏ i : I, signVal (ipGadget (α i) (β i))) *
              (∏ i : I, signVal (ipGadget (α i) (β' i))) =
              ∏ i : I, signVal (ipGadget (β i + β' i) (α i)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [signVal_ipGadget_add_left, ipGadget_comm (β i), ipGadget_comm (β' i)]
          rw [← hprod]; ring
      _ = ∑ β : I → BitString b, ∑ β' : I → BitString b,
            q β * q β' * (if β = β' then (2 : ℝ) ^ (b * I.card) else 0) := by
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
          congr 1
          rw [← Fintype.prod_sum (fun (i : I) (x : BitString b) =>
            signVal (ipGadget (β i + β' i) x))]
          simp_rw [sum_signVal_ipGadget]
          by_cases hbb : β = β'
          · subst hbb
            have h0 : ∀ i : I, β i + β i = 0 := fun i => by
              funext k; simp [Bool.add_eq_xor, Bool.zero_eq_false]
            simp [h0, pow_mul]
          · simp only [hbb, ↓reduceIte]
            have hex : ∃ i : I, β i + β' i ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hbb; funext i k
              have hi := congrFun (hall i) k
              simp only [Pi.add_apply, Bool.add_eq_xor, Pi.zero_apply, Bool.zero_eq_false] at hi
              cases h1 : β i k <;> cases h2 : β' i k <;> simp_all
            obtain ⟨i₀, hi₀⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      _ = (2 : ℝ) ^ (b * I.card) * ∑ β : I → BitString b, q β ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_eq_single β]
          · simp [sq, mul_comm]
          · intro β' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrew]
  calc |∑ α : I → BitString b, p α * Hq α|
      ≤ ∑ α : I → BitString b, |p α| * |Hq α| := by
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun α => p α * Hq α) Finset.univ
    _ ≤ √(∑ α : I → BitString b, |p α| ^ 2) * √(∑ α : I → BitString b, |Hq α| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ α : I → BitString b, p α ^ 2) *
          √((2 : ℝ) ^ (b * I.card) * ∑ β : I → BitString b, q β ^ 2) := by
        simp only [sq_abs, hparseval]
    _ = (2 : ℝ) ^ (((b : ℝ) * (I.card : ℝ)) / 2) *
          √(∑ α : I → BitString b, p α ^ 2) * √(∑ β : I → BitString b, q β ^ 2) := by
        have h2sqrt : √((2 : ℝ) ^ (b * I.card)) = (2 : ℝ) ^ (((b : ℝ) * (I.card : ℝ)) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul, mul_one_div]
        rw [Real.sqrt_mul (by positivity), h2sqrt]
        ring

/-- Exact Fourier expansion of `𝒟_{G^J(X, Y)}(z)` indexed by subsets `S : Finset J`. -/
theorem gadget_dist_fourier_expansion {ι : Type*} [DecidableEq ι] {b : ℕ} (J : Finset ι)
    (μ ν : FinDist (J → BitString b)) (z : J → Bool) :
    ((μ.prod ν).map fun p => ipGadgetOn J p.1 p.2).prob z =
      (2 : ℝ) ^ (-(J.card : ℤ)) *
        (1 + ∑ S ∈ (Finset.univ : Finset (Finset J)).filter Finset.Nonempty,
          chi ℝ S z *
            ∑ α : ↥(S.image Subtype.val) → BitString b,
            ∑ β : ↥(S.image Subtype.val) → BitString b,
              (μ.marginal (Finset.image_subset_iff.mpr fun i _ => i.2)).prob α *
              (ν.marginal (Finset.image_subset_iff.mpr fun i _ => i.2)).prob β *
              ∏ i : ↥(S.image Subtype.val), signVal (ipGadget (α i) (β i))) := by
  -- Express `1_{G^J(α, β) = z} = 2^{-|J|} ∑_{S : Finset J} χ_S(z) ∏_{i ∈ S} (-1)^{G(α_i, β_i)}`.
  have hind (α β : J → BitString b) :
      (if ipGadgetOn J α β = z then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (-(J.card : ℤ)) *
          ∑ S : Finset J, chi ℝ S z * ∏ i ∈ S, signVal (ipGadget (α i) (β i)) := by
    have hprod : ∏ i : J, (1 + signVal (z i) * signVal (ipGadget (α i) (β i))) =
        if ipGadgetOn J α β = z then (2 : ℝ) ^ J.card else 0 := by
      have hfactor (i : J) :
          1 + signVal (z i) * signVal (ipGadget (α i) (β i)) =
            if ipGadget (α i) (β i) = z i then (2 : ℝ) else 0 := by
        cases ipGadget (α i) (β i) <;> cases z i <;> norm_num
      simp_rw [hfactor]
      rw [Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hiff : (∀ i : J, ipGadget (α i) (β i) = z i) ↔ ipGadgetOn J α β = z :=
        ⟨fun h => funext h, fun h i => congrFun h i⟩
      have hiff2 : (∀ i ∈ (Finset.univ : Finset J), ipGadget (α i) (β i) = z i) ↔
          ipGadgetOn J α β = z := by
        simpa using hiff
      simp only [hiff2]
    have hexp : ∏ i : J, (1 + signVal (z i) * signVal (ipGadget (α i) (β i))) =
        ∑ S : Finset J, chi ℝ S z * ∏ i ∈ S, signVal (ipGadget (α i) (β i)) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [chi_eq_prod_signVal, Finset.prod_mul_distrib]
    rw [← hexp, hprod, zpow_neg, zpow_natCast]
    split_ifs
    · exact (inv_mul_cancel₀ (by positivity)).symm
    · simp
  rw [FinDist.map_prob, Finset.sum_filter]
  have hite (p : (J → BitString b) × (J → BitString b)) :
      (if ipGadgetOn J p.1 p.2 = z then (μ.prod ν).prob p else 0) =
        (μ.prod ν).prob p * (if ipGadgetOn J p.1 p.2 = z then (1 : ℝ) else 0) := by
    split_ifs <;> ring
  simp_rw [hite, hind, Fintype.sum_prod_type, FinDist.prod_prob]
  -- Pull out `2^{-|J|}` and swap sums.
  have hstep :
      (∑ α : J → BitString b, ∑ β : J → BitString b,
        μ.prob α * ν.prob β *
          ((2 : ℝ) ^ (-(J.card : ℤ)) *
            ∑ S : Finset J, chi ℝ S z * ∏ i ∈ S, signVal (ipGadget (α i) (β i)))) =
      (2 : ℝ) ^ (-(J.card : ℤ)) *
        ∑ S : Finset J, chi ℝ S z *
          ∑ α : J → BitString b, ∑ β : J → BitString b,
            μ.prob α * ν.prob β * ∏ i ∈ S, signVal (ipGadget (α i) (β i)) := by
    rw [Finset.mul_sum]
    have h1 : ∀ α β : J → BitString b,
        μ.prob α * ν.prob β * ((2 : ℝ) ^ (-(J.card : ℤ)) *
          ∑ S : Finset J, chi ℝ S z * ∏ i ∈ S, signVal (ipGadget (α i) (β i))) =
        ∑ S : Finset J, (2 : ℝ) ^ (-(J.card : ℤ)) * chi ℝ S z *
          (μ.prob α * ν.prob β * ∏ i ∈ S, signVal (ipGadget (α i) (β i))) := fun α β => by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]
    conv_lhs => enter [2, α]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [mul_assoc]
  rw [hstep]
  congr 1
  -- Split off `S = ∅` (which contributes `1`) from nonempty `S`.
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset J)) Finset.Nonempty,
    add_comm]
  congr 1
  · have hfilt : (Finset.univ : Finset (Finset J)).filter (fun S => ¬S.Nonempty) = {∅} := by
      ext S; simp [Finset.not_nonempty_iff_eq_empty]
    rw [hfilt, Finset.sum_singleton, chi_empty, one_mul]
    simp only [Finset.prod_empty, mul_one, ← Finset.mul_sum, ν.sum_prob, μ.sum_prob]
  · refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    let I : Finset ι := S.image Subtype.val
    have hIJ : I ⊆ J := Finset.image_subset_iff.mpr fun i _ => i.2
    -- Collapse sums over `α, β : J → BitString b` to marginals on `I`.
    have hprod_eq (α β : J → BitString b) :
        ∏ i ∈ S, signVal (ipGadget (α i) (β i)) =
          ∏ i : I,
            signVal (ipGadget (FinDist.restrictVec hIJ α i) (FinDist.restrictVec hIJ β i)) := by
      rw [← Finset.prod_coe_sort S]
      refine Fintype.prod_equiv
        { toFun := fun i => ⟨i.1.1, Finset.mem_image_of_mem Subtype.val i.2⟩
          invFun := fun i =>
            ⟨⟨i.1, hIJ i.2⟩, by
              obtain ⟨j, hjS, hji⟩ := Finset.mem_image.mp i.2
              have heq : j = ⟨i.1, hIJ i.2⟩ := Subtype.ext hji
              exact heq ▸ hjS⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl } _ _ fun _ => rfl
    simp_rw [hprod_eq]
    have hsum_collapse :
        (∑ α : J → BitString b, ∑ β : J → BitString b,
          μ.prob α * ν.prob β *
            ∏ i : I,
              signVal (ipGadget (FinDist.restrictVec hIJ α i) (FinDist.restrictVec hIJ β i))) =
        ∑ α' : I → BitString b, ∑ β' : I → BitString b,
          (μ.marginal hIJ).prob α' * (ν.marginal hIJ).prob β' *
            ∏ i : I, signVal (ipGadget (α' i) (β' i)) := by
      calc ∑ α : J → BitString b, ∑ β : J → BitString b,
            μ.prob α * ν.prob β *
              ∏ i : I,
                signVal (ipGadget (FinDist.restrictVec hIJ α i) (FinDist.restrictVec hIJ β i))
          = ∑ α : J → BitString b, μ.prob α *
              ∑ β' : I → BitString b, (ν.marginal hIJ).prob β' *
                ∏ i : I, signVal (ipGadget (FinDist.restrictVec hIJ α i) (β' i)) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [FinDist.sum_marginal_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
        _ = ∑ β' : I → BitString b, (ν.marginal hIJ).prob β' *
              ∑ α : J → BitString b, μ.prob α *
                ∏ i : I, signVal (ipGadget (FinDist.restrictVec hIJ α i) (β' i)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β' _ => ?_
            refine Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ β' : I → BitString b, (ν.marginal hIJ).prob β' *
              ∑ α' : I → BitString b, (μ.marginal hIJ).prob α' *
                ∏ i : I, signVal (ipGadget (α' i) (β' i)) := by
            refine Finset.sum_congr rfl fun β' _ => ?_
            congr 1
            exact (FinDist.sum_map_mul μ (FinDist.restrictVec hIJ)
              (fun α' => ∏ i : I, signVal (ipGadget (α' i) (β' i)))).symm
        _ = _ := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => by ring
    exact hsum_collapse

/-- **Lemma 2.9 (`lem:pointwise_uniform`, [GLMWZ16, Lemma 13])**: If independent `X, Y ∈ Λ^J`
(`J ⊆ [n]`, `n ≥ 2`, `b ≥ 20 log₂ n`) are `δ_X`-dense and `δ_Y`-dense with `δ_X + δ_Y ≥ 1.4`, then
for every `z ∈ {0, 1}^J`,
`|𝒟_{G^J(X, Y)}(z) - 2^{-|J|}| ≤ n^{-2} · 2^{-|J|}`. -/
theorem pointwise_uniform {n b : ℕ} (hn : 2 ≤ n) (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    (J : Finset (Fin n)) {δX δY : ℝ} (hδ : 1.4 ≤ δX + δY)
    {μ ν : FinDist (J → BitString b)} (hμ : μ.IsDense δX) (hν : ν.IsDense δY) (z : J → Bool) :
    |((μ.prod ν).map fun p => ipGadgetOn J p.1 p.2).prob z - (2 : ℝ) ^ (-(J.card : ℤ))| ≤
      ((n : ℝ) ^ (-2 : ℤ)) * (2 : ℝ) ^ (-(J.card : ℤ)) := by
  rw [gadget_dist_fourier_expansion]
  let term (S : Finset J) : ℝ :=
    chi ℝ S z *
      ∑ α : ↥(S.image Subtype.val) → BitString b,
      ∑ β : ↥(S.image Subtype.val) → BitString b,
        (μ.marginal (Finset.image_subset_iff.mpr fun i _ => i.2)).prob α *
        (ν.marginal (Finset.image_subset_iff.mpr fun i _ => i.2)).prob β *
        ∏ i : ↥(S.image Subtype.val), signVal (ipGadget (α i) (β i))
  have hsub : (2 : ℝ) ^ (-(J.card : ℤ)) *
        (1 + ∑ S ∈ (Finset.univ : Finset (Finset J)).filter Finset.Nonempty, term S) -
      (2 : ℝ) ^ (-(J.card : ℤ)) =
      (2 : ℝ) ^ (-(J.card : ℤ)) *
        ∑ S ∈ (Finset.univ : Finset (Finset J)).filter Finset.Nonempty, term S := by
    ring
  change |(2 : ℝ) ^ (-(J.card : ℤ)) *
        (1 + ∑ S ∈ (Finset.univ : Finset (Finset J)).filter Finset.Nonempty, term S) -
      (2 : ℝ) ^ (-(J.card : ℤ))| ≤ _
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(J.card : ℤ))), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- Bound each nonempty subset `S` by `(n : ℝ) ^ (-4 * S.card)`.
  have hterm (S : Finset J) : |term S| ≤ ((n : ℝ) ^ (-4 : ℤ)) ^ S.card := by
    dsimp only [term]
    let I : Finset (Fin n) := S.image Subtype.val
    have hIJ : I ⊆ J := Finset.image_subset_iff.mpr fun i _ => i.2
    have hIcard : I.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    rw [abs_mul, abs_chi, one_mul]
    have hhad := abs_sum_ipGadget_hadamard_le I (μ.marginal hIJ).prob (ν.marginal hIJ).prob
    have hμ2 : ∑ α, (μ.marginal hIJ).prob α ^ 2 ≤
        (2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ))) :=
      (μ.marginal hIJ).sum_prob_sq_le (hμ I hIJ)
    have hν2 : ∑ β, (ν.marginal hIJ).prob β ^ 2 ≤
        (2 : ℝ) ^ (-(δY * (b : ℝ) * (I.card : ℝ))) :=
      (ν.marginal hIJ).sum_prob_sq_le (hν I hIJ)
    have hsqrt_pow (e : ℝ) : √((2 : ℝ) ^ e) = (2 : ℝ) ^ (e / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
    calc _ ≤ (2 : ℝ) ^ (((b : ℝ) * (I.card : ℝ)) / 2) *
            √((2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ)))) *
            √((2 : ℝ) ^ (-(δY * (b : ℝ) * (I.card : ℝ)))) := by
          exact hhad.trans (by gcongr)
      _ = (2 : ℝ) ^ (-((δX + δY - 1) * (b : ℝ) * (I.card : ℝ) / 2)) := by
          rw [hsqrt_pow, hsqrt_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(4 * Real.logb 2 (n : ℝ) * (S.card : ℝ))) := by
          rw [hIcard]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
          have hcoef : 4 * Real.logb 2 (n : ℝ) ≤ (δX + δY - 1) * (b : ℝ) / 2 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg S.card)
          linarith
      _ = ((n : ℝ) ^ (-4 : ℤ)) ^ S.card := by
          rw [show -(4 * Real.logb 2 (n : ℝ) * (S.card : ℝ)) =
              (Real.logb 2 (n : ℝ)) * ((-4 : ℝ) * (S.card : ℝ)) by ring,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) hnPos,
            Real.rpow_mul hnPos.le, Real.rpow_natCast]
          congr 1
          rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  calc |∑ S ∈ (Finset.univ : Finset (Finset J)).filter Finset.Nonempty, term S|
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset J)).filter Finset.Nonempty, |term S| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset J)).filter Finset.Nonempty,
          ((n : ℝ) ^ (-4 : ℤ)) ^ S.card :=
        Finset.sum_le_sum fun S _ => hterm S
    _ = (1 + (n : ℝ) ^ (-4 : ℤ)) ^ J.card - 1 := by
        have hpow : (Finset.univ : Finset (Finset J)).filter Finset.Nonempty =
            (Finset.univ : Finset J).powerset.filter Finset.Nonempty := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
            Finset.subset_univ]
        rw [hpow, sum_powerset_nonempty_pow, Finset.card_univ, Fintype.card_coe]
    _ ≤ (1 + (n : ℝ) ^ (-4 : ℤ)) ^ n - 1 := by
        have hJn : J.card ≤ n := (Finset.card_le_univ J).trans_eq (Fintype.card_fin n)
        have hbase : 1 ≤ 1 + (n : ℝ) ^ (-4 : ℤ) := by
          have : 0 ≤ (n : ℝ) ^ (-4 : ℤ) := by positivity
          linarith
        linarith [pow_le_pow_right₀ hbase hJn]
    _ ≤ 2 * (n : ℝ) * (n : ℝ) ^ (-4 : ℤ) := by
        refine one_add_pow_sub_one_le (by positivity) ?_
        have h1 : (n : ℝ) * (n : ℝ) ^ (-4 : ℤ) = ((n : ℝ) ^ 3)⁻¹ := by
          rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
          field_simp [hnPos.ne']
        rw [h1, inv_le_comm₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
        linarith
    _ ≤ (n : ℝ) ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, show (2 : ℤ) = (2 : ℕ) from rfl,
          zpow_natCast, zpow_natCast]
        have hrew : 2 * (n : ℝ) * ((n : ℝ) ^ 4)⁻¹ = 2 / (n : ℝ) ^ 3 := by
          field_simp [hnPos.ne']
        rw [hrew, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-! ### Proposition 4.3: Density restoration (`prop:restore_density`, [CFKMP19, Prop. 11]) -/

/-- **Proposition 4.3 (`prop:restore_density`, [CFKMP19, Proposition 11])**: Let `J` be a set of
coordinates, `δ : ℝ`, and `μ` a distribution on `Λ^J`. Let `I ⊆ J` be a maximal subset (by
inclusion or cardinality) such that `(μ.marginal hIJ).minEntropy < δ · b · |I|` (equivalently
`∃ α, (μ.marginal hIJ).prob α > 2^{-δ b |I|}`). For any `α ∈ Λ^I` with
`(μ.marginal hIJ).prob α > 2^{-δ b |I|}`, the conditional distribution `X_{J \ I} | X_I = α` is
`δ`-dense. -/
theorem restore_density {ι : Type*} [DecidableEq ι] {b : ℕ} {J I : Finset ι} (hIJ : I ⊆ J)
    {δ : ℝ} (μ : FinDist (J → BitString b))
    (hmax : ∀ (I' : Finset ι) (hI'J : I' ⊆ J), I ⊂ I' →
      ∀ γ : I' → BitString b, (μ.marginal hI'J).prob γ ≤ (2 : ℝ) ^ (-(δ * (b : ℝ) * (I'.card : ℝ))))
    {α : I → BitString b}
    (hα : (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) < (μ.marginal hIJ).prob α) :
    let hαpos : 0 < (μ.marginal hIJ).prob α := lt_trans (by positivity) hα
    ((μ.cond (FinDist.restrictVec hIJ) α hαpos).marginal
      (Finset.sdiff_subset (s := J) (t := I))).IsDense δ := by
  intro hαpos K hKs β
  by_cases hKempty : K = ∅
  · subst hKempty
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    exact FinDist.prob_le_one _ β
  have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKempty
  have hdisj : Disjoint I K :=
    Finset.disjoint_left.mpr fun i hiI hiK => (Finset.mem_sdiff.mp (hKs hiK)).2 hiI
  have hI'J : I ∪ K ⊆ J := Finset.union_subset hIJ (hKs.trans Finset.sdiff_subset)
  have hIss : I ⊂ I ∪ K := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => by
    obtain ⟨k, hk⟩ := hKne
    exact Finset.disjoint_left.mp hdisj (heq ▸ Finset.mem_union_right I hk) hk⟩
  -- Glue `α : I → BitString b` and `β : K → BitString b` into `γ : (I ∪ K) → BitString b`.
  let γ : ↥(I ∪ K) → BitString b := fun i =>
    if hi : i.1 ∈ I then α ⟨i.1, hi⟩
    else β ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi⟩
  -- Relate `𝒟_{X_{I ∪ K}}(γ) = 𝒟_{X_I}(α) * 𝒟_{X_K | X_I = α}(β)`.
  have hchain :
      (((μ.cond (FinDist.restrictVec hIJ) α hαpos).marginal Finset.sdiff_subset).marginal
          hKs).prob β *
        (μ.marginal hIJ).prob α = (μ.marginal hI'J).prob γ := by
    -- Simplify the double marginal on the conditional distribution to a sum over `x`.
    have hmarg :
        (((μ.cond (FinDist.restrictVec hIJ) α hαpos).marginal Finset.sdiff_subset).marginal
            hKs).prob β =
        ∑ x : J → BitString b with
          FinDist.restrictVec (hKs.trans Finset.sdiff_subset) x = β ∧
          FinDist.restrictVec hIJ x = α,
          μ.prob x / (μ.marginal hIJ).prob α := by
      rw [FinDist.marginal_marginal, FinDist.marginal_prob, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcp := FinDist.cond_prob μ (FinDist.restrictVec hIJ) α hαpos x
      have hden : (μ.map (FinDist.restrictVec hIJ)).prob α = (μ.marginal hIJ).prob α := rfl
      rw [hden] at hcp
      by_cases h1 : FinDist.restrictVec (hKs.trans Finset.sdiff_subset) x = β <;>
        by_cases h2 : FinDist.restrictVec hIJ x = α <;> simp [h1, h2, hcp]
    rw [hmarg, ← Finset.sum_div, div_mul_cancel₀ _ hαpos.ne', FinDist.marginal_prob]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hβx, hαx⟩
      funext i
      by_cases hi : i.1 ∈ I
      · simp only [FinDist.restrictVec_apply, γ, hi, ↓reduceDIte]
        exact congrFun hαx ⟨i.1, hi⟩
      · have hiK : i.1 ∈ K := (Finset.mem_union.mp i.2).resolve_left hi
        simp only [FinDist.restrictVec_apply, γ, hi, ↓reduceDIte]
        exact congrFun hβx ⟨i.1, hiK⟩
    · intro hγx
      refine ⟨funext fun k => ?_, funext fun i => ?_⟩
      · have hkI : k.1 ∉ I := fun h => Finset.disjoint_left.mp hdisj h k.2
        have h := congrFun hγx ⟨k.1, Finset.mem_union_right I k.2⟩
        simpa [FinDist.restrictVec_apply, γ, hkI] using h
      · have h := congrFun hγx ⟨i.1, Finset.mem_union_left K i.2⟩
        simpa [FinDist.restrictVec_apply, γ, i.2] using h
  have hγle := hmax (I ∪ K) hI'J hIss γ
  rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add] at hγle
  have hexp : (2 : ℝ) ^ (-(δ * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) =
      (2 : ℝ) ^ (-(δ * (b : ℝ) * (K.card : ℝ))) * (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hexp] at hγle
  by_contra hgt
  push Not at hgt
  have hprod : (2 : ℝ) ^ (-(δ * (b : ℝ) * (K.card : ℝ))) *
      (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) <
      (((μ.cond (FinDist.restrictVec hIJ) α hαpos).marginal Finset.sdiff_subset).marginal
          hKs).prob β *
        (μ.marginal hIJ).prob α :=
    mul_lt_mul'' hgt hα (by positivity) (by positivity)
  linarith

end Papers.arxiv_2511_17227
