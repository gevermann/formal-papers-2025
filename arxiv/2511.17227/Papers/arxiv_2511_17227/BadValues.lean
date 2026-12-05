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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bad Values and Biased Values for Dense Distributions

Formalization of the `δ`-bad value bound (`def:bad_value`, `lem:few_bad_value`,
`def:biased_value`, `lem:few_non_biased_value`, `lem:bias_is_not_bad`) from Section 4
(`contents/construct.tex`) and Appendix A (`contents/appendix.tex`) of arXiv:2511.17227
(originally from Chattopadhyay–Filmus–Koroth–Meir–Pitassi [CFKMP19, Theorem 7]).
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset

/-! ### Elementary subset-sum helper -/

/-- For `0 ≤ r` with `m · r ≤ 1 / 2`, `(1 + r)^m ≤ 1 + 2 m r`. -/
private theorem one_add_pow_le_one_add_two_mul {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hmr : (m : ℝ) * r ≤ 1 / 2) :
    (1 + r) ^ m ≤ 1 + 2 * (m : ℝ) * r := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hkr : (k : ℝ) * r ≤ 1 / 2 := by
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith
    have hk := ih hkr
    have hmul : (1 + r) ^ (k + 1) ≤ (1 + 2 * (k : ℝ) * r) * (1 + r) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hk (by linarith)
    have hsq : 2 * (k : ℝ) * r * r ≤ r := by nlinarith
    push_cast
    nlinarith

/-- Sum of `r ^ |I|` over nonempty subsets `I ⊆ S` is bounded by `2 |S| r` when `|S| r ≤ 1 / 2`. -/
theorem sum_nonempty_powerset_rpow_le {ι : Type*} (S : Finset ι) {r : ℝ}
    (hr : 0 ≤ r) (hSr : (S.card : ℝ) * r ≤ 1 / 2) :
    ∑ I ∈ S.powerset.filter Finset.Nonempty, r ^ I.card ≤ 2 * (S.card : ℝ) * r := by
  classical
  have hbinom : ∑ I ∈ S.powerset, r ^ I.card = (1 + r) ^ S.card := by
    have h := Finset.prod_one_add (s := S) (f := fun _ => r)
    simpa [Finset.prod_const, Finset.card_univ] using h.symm
  have hsplit : ∑ I ∈ S.powerset, r ^ I.card =
      1 + ∑ I ∈ S.powerset.filter Finset.Nonempty, r ^ I.card := by
    have hmem : (∅ : Finset ι) ∈ S.powerset := Finset.empty_mem_powerset S
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Finset.card_empty, pow_zero]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext I
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  have hpow := one_add_pow_le_one_add_two_mul hr hSr
  linarith

/-! ### Definitions: `δ`-bad values (`def:bad_value`) and `η`-biased values (`def:biased_value`) -/

/-- Event probability `Pr[G^I(α_I, Y_I) = z]` for fixed `α ∈ Λ^J` and `Y ~ ν`. -/
@[expose] noncomputable def gadgetEventProb {ι : Type*} [DecidableEq ι] {b : ℕ} {J I : Finset ι}
    (hIJ : I ⊆ J) (ν : FinDist (J → BitString b)) (α : J → BitString b) (z : I → Bool) : ℝ :=
  (ν.map fun y => ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y)).prob z

theorem gadgetEventProb_eq_map {ι : Type*} [DecidableEq ι] {b : ℕ} {J I : Finset ι}
    (hIJ : I ⊆ J) (ν : FinDist (J → BitString b)) (α : J → BitString b) (z : I → Bool) :
    gadgetEventProb hIJ ν α z =
      (ν.map fun y =>
        ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y)).prob z := rfl

/-- **Definition 4.4 (`def:bad_value`)**: A value `α ∈ Λ^J` is `δ`-bad for `Y ~ ν` if there exist
`I ⊆ J` and `z ∈ {0, 1}^I` such that either `Pr[G^I(α_I, Y_I) = z] < 2^(-(|I| + 1))` or (when this
probability is positive) `(Y_{J \ I} | G^I(α_I, Y_I) = z)` is not `δ`-dense. -/
@[expose] def IsBadValue {ι : Type*} [DecidableEq ι] {b : ℕ} {J : Finset ι}
    (δ : ℝ) (ν : FinDist (J → BitString b)) (α : J → BitString b) : Prop :=
  ∃ (I : Finset ι) (hIJ : I ⊆ J) (z : I → Bool),
    gadgetEventProb hIJ ν α z < (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ∨
    ∃ hpos : 0 < gadgetEventProb hIJ ν α z,
      ¬(((ν.cond (fun y => ipGadgetOn I (FinDist.restrictVec hIJ α)
            (FinDist.restrictVec hIJ y)) z hpos).marginal
              (Finset.sdiff_subset (s := J) (t := I))).IsDense δ)

/-- The slice mass `ϕ_{I, K, β}(γ) = Pr[Y_I = γ ∧ Y_K = β]` (`appendix.tex:38`). -/
noncomputable def sliceMass {ι : Type*} [DecidableEq ι] {b : ℕ} {J I K : Finset ι}
    (hIJ : I ⊆ J) (hKJ : K ⊆ J) (ν : FinDist (J → BitString b))
    (β : K → BitString b) (γ : I → BitString b) : ℝ :=
  ∑ y : J → BitString b with
    FinDist.restrictVec hIJ y = γ ∧ FinDist.restrictVec hKJ y = β, ν.prob y

/-- The normalized Fourier coefficient
`ϕ̂_{I, K, β}(a) = 2^(-b |I|) ∑_{γ ∈ Λ^I} ϕ_{I, K, β}(γ) (-1)^⟨a, γ⟩` (`appendix.tex:43,53`). -/
noncomputable def sliceHat {ι : Type*} [DecidableEq ι] {b : ℕ} {J I K : Finset ι}
    (hIJ : I ⊆ J) (hKJ : K ⊆ J) (ν : FinDist (J → BitString b))
    (β : K → BitString b) (a : I → BitString b) : ℝ :=
  (2 : ℝ) ^ (-(b * I.card : ℤ)) *
    ∑ γ : I → BitString b,
      sliceMass hIJ hKJ ν β γ * ∏ i : I, signVal (ipGadget (a i) (γ i))

/-- **Definition A.1 (`def:biased_value`)**: A value `α ∈ Λ^J` is `η`-biased for `Y ~ ν` with
respect to `K ⊆ J` if for every nonempty `I ⊆ J \ K` and every `β ∈ Λ^K`,
`|ϕ̂_{I, K, β}(α_I)| ≤ η · 2^(-1.1 b |I|)`. -/
def IsBiasedValue {ι : Type*} [DecidableEq ι] {b : ℕ} {J K : Finset ι} (hKJ : K ⊆ J)
    (η : ℝ) (ν : FinDist (J → BitString b)) (α : J → BitString b) : Prop :=
  ∀ (I : Finset ι) (hIK : I ⊆ J \ K), I.Nonempty → ∀ (β : K → BitString b),
    |sliceHat (hIK.trans Finset.sdiff_subset) hKJ ν β
        (FinDist.restrictVec (hIK.trans Finset.sdiff_subset) α)| ≤
      η * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ))

/-! ### Parseval identity and joint Fourier expansion for `sliceMass` -/

/-- Sum of `∏_{i : I} (-1)^⟨a_i, γ_i⟩` over `a : I → BitString b` is `2^(b |I|)` if `γ = 0`
and `0` otherwise. -/
private theorem sum_prod_signVal_ipGadget {ι : Type*} [DecidableEq ι] {b : ℕ} (I : Finset ι)
    (γ : I → BitString b) :
    ∑ a : I → BitString b, ∏ i : I, signVal (ipGadget (a i) (γ i)) =
      if γ = 0 then (2 : ℝ) ^ (b * I.card) else 0 := by
  have hfactor :
      ∑ a : I → BitString b, ∏ i : I, signVal (ipGadget (a i) (γ i)) =
        ∏ i : I, ∑ u : BitString b, signVal (ipGadget u (γ i)) :=
    (Fintype.prod_sum (fun (i : I) (u : BitString b) => signVal (ipGadget u (γ i)))).symm
  rw [hfactor]
  have hcomm (i : I) :
      ∑ u : BitString b, signVal (ipGadget u (γ i)) =
        if γ i = 0 then (2 : ℝ) ^ b else 0 := by
    simp_rw [ipGadget_comm _ (γ i)]
    exact sum_signVal_ipGadget (γ i)
  simp_rw [hcomm]
  by_cases h0 : γ = 0
  · subst h0
    simp [pow_mul]
  · simp only [h0, ↓reduceIte]
    have hex : ∃ i : I, γ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Parseval identity for `sliceHat` (`appendix.tex:53`):
`∑_{a ∈ Λ^I} ϕ̂_{I, K, β}(a)^2 = 2^(-b |I|) ∑_{γ ∈ Λ^I} ϕ_{I, K, β}(γ)^2`. -/
theorem sum_sliceHat_sq {ι : Type*} [DecidableEq ι] {b : ℕ} {J I K : Finset ι}
    (hIJ : I ⊆ J) (hKJ : K ⊆ J) (ν : FinDist (J → BitString b)) (β : K → BitString b) :
    ∑ a : I → BitString b, sliceHat hIJ hKJ ν β a ^ 2 =
      (2 : ℝ) ^ (-(b * I.card : ℤ)) * ∑ γ : I → BitString b, sliceMass hIJ hKJ ν β γ ^ 2 := by
  simp only [sliceHat, mul_pow, ← Finset.mul_sum]
  have hsq :
      ∑ a : I → BitString b,
        (∑ γ : I → BitString b,
          sliceMass hIJ hKJ ν β γ * ∏ i : I, signVal (ipGadget (a i) (γ i))) ^ 2 =
      (2 : ℝ) ^ (b * I.card) * ∑ γ : I → BitString b, sliceMass hIJ hKJ ν β γ ^ 2 := by
    calc ∑ a : I → BitString b,
          (∑ γ : I → BitString b,
            sliceMass hIJ hKJ ν β γ * ∏ i : I, signVal (ipGadget (a i) (γ i))) ^ 2
        = ∑ a : I → BitString b, ∑ γ : I → BitString b, ∑ γ' : I → BitString b,
            sliceMass hIJ hKJ ν β γ * sliceMass hIJ hKJ ν β γ' *
              ∏ i : I, signVal (ipGadget (a i) (γ i + γ' i)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ' _ => ?_
          have hmul :
              (∏ i : I, signVal (ipGadget (a i) (γ i))) *
                (∏ i : I, signVal (ipGadget (a i) (γ' i))) =
              ∏ i : I, signVal (ipGadget (a i) (γ i + γ' i)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [ipGadget_comm (a i), ipGadget_comm (a i), ipGadget_comm (a i),
              signVal_ipGadget_add_left]
          rw [← hmul]; ring
      _ = ∑ γ : I → BitString b, ∑ γ' : I → BitString b,
            sliceMass hIJ hKJ ν β γ * sliceMass hIJ hKJ ν β γ' *
              ∑ a : I → BitString b, ∏ i : I, signVal (ipGadget (a i) (γ i + γ' i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ' _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ γ : I → BitString b, ∑ γ' : I → BitString b,
            sliceMass hIJ hKJ ν β γ * sliceMass hIJ hKJ ν β γ' *
              (if γ + γ' = 0 then (2 : ℝ) ^ (b * I.card) else 0) := by
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
          congr 1
          exact sum_prod_signVal_ipGadget I (γ + γ')
      _ = (2 : ℝ) ^ (b * I.card) * ∑ γ : I → BitString b, sliceMass hIJ hKJ ν β γ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_eq_single γ]
          · have hself : γ + γ = 0 := by
              funext i k; simp [Bool.add_eq_xor, Bool.zero_eq_false]
            simp [hself, sq, mul_comm]
          · intro γ' _ hne
            have hne0 : γ + γ' ≠ 0 := by
              intro h0; apply hne; funext i k
              have hik := congrFun (congrFun h0 i) k
              simp only [Pi.add_apply, Bool.add_eq_xor, Pi.zero_apply, Bool.zero_eq_false] at hik
              cases h1 : γ i k <;> cases h2 : γ' i k <;> simp_all
            simp [hne0]
          · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsq]
  have h2z : (2 : ℝ) ^ (-(b * I.card : ℤ)) = ((2 : ℝ) ^ (b * I.card))⁻¹ := by
    rw [← Int.natCast_mul, zpow_neg, zpow_natCast]
  rw [h2z]
  have h2pos : (2 : ℝ) ^ (b * I.card) ≠ 0 := by positivity
  field_simp [h2pos]

/-- For disjoint `I, K ⊆ J`, the sum of squared `sliceMass` values over `(β, γ)` equals the
squared `ℓ²` norm of the marginal on `I ∪ K`, hence is at most `2^(-δ b (|I| + |K|))`. -/
theorem sum_sliceMass_sq_le {ι : Type*} [DecidableEq ι] {b : ℕ} {J I K : Finset ι}
    (hIJ : I ⊆ J) (hKJ : K ⊆ J) (hdisj : Disjoint I K) {δ : ℝ}
    {ν : FinDist (J → BitString b)} (hν : ν.IsDense δ) :
    ∑ β : K → BitString b, ∑ γ : I → BitString b, sliceMass hIJ hKJ ν β γ ^ 2 ≤
      (2 : ℝ) ^ (-(δ * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) := by
  have hIKJ : I ∪ K ⊆ J := Finset.union_subset hIJ hKJ
  let eqv : (K → BitString b) × (I → BitString b) ≃ (↥(I ∪ K) → BitString b) :=
    { toFun := fun p i =>
        if hi : i.1 ∈ I then p.2 ⟨i.1, hi⟩
        else p.1 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi⟩
      invFun := fun w =>
        (fun k => w ⟨k.1, Finset.mem_union_right I k.2⟩,
         fun i => w ⟨i.1, Finset.mem_union_left K i.2⟩)
      left_inv := fun ⟨β, γ⟩ => by
        ext k u
        · have hkI : k.1 ∉ I := Finset.disjoint_right.mp hdisj k.2
          simp [hkI]
        · simp [k.2]
      right_inv := fun w => by
        funext i
        by_cases hi : i.1 ∈ I <;> simp [hi] }
  have hmass (p : (K → BitString b) × (I → BitString b)) :
      sliceMass hIJ hKJ ν p.1 p.2 = (ν.marginal hIKJ).prob (eqv p) := by
    rw [sliceMass, FinDist.marginal_prob]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hi : i.1 ∈ I
      · simp only [FinDist.restrictVec_apply, eqv, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact congrFun h1 ⟨i.1, hi⟩
      · have hiK : i.1 ∈ K := (Finset.mem_union.mp i.2).resolve_left hi
        simp only [FinDist.restrictVec_apply, eqv, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact congrFun h2 ⟨i.1, hiK⟩
    · intro heq
      constructor
      · funext i
        have hi := congrFun heq ⟨i.1, Finset.mem_union_left K i.2⟩
        simpa [FinDist.restrictVec_apply, eqv, i.2] using hi
      · funext k
        have hkI : k.1 ∉ I := Finset.disjoint_right.mp hdisj k.2
        have hk := congrFun heq ⟨k.1, Finset.mem_union_right I k.2⟩
        simpa [FinDist.restrictVec_apply, eqv, hkI] using hk
  have hsum_eq :
      ∑ β : K → BitString b, ∑ γ : I → BitString b, sliceMass hIJ hKJ ν β γ ^ 2 =
        ∑ w : ↥(I ∪ K) → BitString b, (ν.marginal hIKJ).prob w ^ 2 := by
    rw [← Fintype.sum_prod_type']
    simp_rw [hmass]
    exact Equiv.sum_comp eqv (fun w => (ν.marginal hIKJ).prob w ^ 2)
  rw [hsum_eq]
  have hcard : ((I ∪ K).card : ℝ) = (I.card : ℝ) + (K.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  rw [← hcard]
  exact FinDist.sum_prob_sq_le (ν.marginal hIKJ) (hν (I ∪ K) hIKJ)

/-! ### Lemma A.2 (`lem:few_non_biased_value`) -/

/-- Per-subset Markov bound used inside `few_non_biased_value`. -/
private theorem few_non_biased_value_term {ι : Type*} [DecidableEq ι] {b : ℕ} {J K I : Finset ι}
    (hKJ : K ⊆ J) (hIJ : I ⊆ J) (hdisj : Disjoint I K) {δX δY η : ℝ}
    {μ ν : FinDist (J → BitString b)} (hμ : μ.IsDense δX) (hν : ν.IsDense δY)
    (hsumδ : (14 / 10 : ℝ) ≤ δX + δY) (hη : 0 < η)
    (B : Finset (I → BitString b))
    (hB : ∀ a ∈ B, ∃ β : K → BitString b,
      η * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ)) <
        |sliceHat hIJ hKJ ν β a|) :
    ∑ a ∈ B, (μ.marginal hIJ).prob a ≤
      (2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) / η ^ 2 *
        ((2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ))) ^ I.card := by
  set thresh : ℝ := η ^ 2 * (2 : ℝ) ^ (-(22 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ))
  have hthresh_pos : 0 < thresh := by positivity
  have hmarkov :
      (B.card : ℝ) * thresh ≤
        (2 : ℝ) ^ (-(b * I.card : ℤ)) *
          (2 : ℝ) ^ (-(δY * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) := by
    calc (B.card : ℝ) * thresh
        = ∑ _a ∈ B, thresh := by simp
      _ ≤ ∑ a ∈ B, ∑ β : K → BitString b, sliceHat hIJ hKJ ν β a ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨β, hβ⟩ := hB a ha
          have hsq : thresh ≤ sliceHat hIJ hKJ ν β a ^ 2 := by
            have hnonneg : 0 ≤ η * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ)) := by
              positivity
            have hle : (η * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ))) ^ 2 ≤
                |sliceHat hIJ hKJ ν β a| ^ 2 := pow_le_pow_left₀ hnonneg hβ.le 2
            rw [sq_abs] at hle
            have hteq : thresh = (η * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ))) ^ 2 := by
              dsimp only [thresh]
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              have hexp : -(22 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ) =
                  -(11 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ) * ((2 : ℕ) : ℝ) := by
                push_cast; ring
              rw [hexp]
            exact hteq.le.trans hle
          exact hsq.trans (Finset.single_le_sum
            (f := fun β' : K → BitString b => sliceHat hIJ hKJ ν β' a ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ β))
      _ ≤ ∑ a : I → BitString b, ∑ β : K → BitString b, sliceHat hIJ hKJ ν β a ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg
            (f := fun a : I → BitString b => ∑ β : K → BitString b, sliceHat hIJ hKJ ν β a ^ 2)
            fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ β : K → BitString b, ∑ a : I → BitString b, sliceHat hIJ hKJ ν β a ^ 2 :=
          Finset.sum_comm
      _ = (2 : ℝ) ^ (-(b * I.card : ℤ)) *
            ∑ β : K → BitString b, ∑ γ : I → BitString b, sliceMass hIJ hKJ ν β γ ^ 2 := by
          simp_rw [sum_sliceHat_sq]
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (-(b * I.card : ℤ)) *
            (2 : ℝ) ^ (-(δY * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sum_sliceMass_sq_le hIJ hKJ hdisj hν) (by positivity)
  have hcard_bound :
      (B.card : ℝ) ≤
        (2 : ℝ) ^ (-(b * I.card : ℤ)) *
          (2 : ℝ) ^ (-(δY * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) / thresh :=
    (le_div_iff₀ hthresh_pos).mpr hmarkov
  calc ∑ a ∈ B, (μ.marginal hIJ).prob a
      ≤ ∑ _a ∈ B, (2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ))) :=
        Finset.sum_le_sum fun a _ => hμ I hIJ a
    _ = (B.card : ℝ) * (2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ))) := by simp
    _ ≤ ((2 : ℝ) ^ (-(b * I.card : ℤ)) *
          (2 : ℝ) ^ (-(δY * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) / thresh) *
          (2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_bound (by positivity)
    _ ≤ (2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) / η ^ 2 *
          ((2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ))) ^ I.card := by
        have hrew :
            ((2 : ℝ) ^ (-(b * I.card : ℤ)) *
              (2 : ℝ) ^ (-(δY * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) / thresh) *
              (2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ))) =
            (2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) / η ^ 2 *
              (2 : ℝ) ^ (-((δX + δY - 12 / 10) * (b : ℝ) * (I.card : ℝ))) := by
          have h2z : (2 : ℝ) ^ (-(b * I.card : ℤ)) =
              (2 : ℝ) ^ (-((b : ℝ) * (I.card : ℝ))) := by
            rw [← Real.rpow_intCast]; push_cast; rfl
          have hcomb :
              (2 : ℝ) ^ (-((b : ℝ) * (I.card : ℝ))) *
                (2 : ℝ) ^ (-(δY * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) *
                (2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ))) *
                ((2 : ℝ) ^ (-(22 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ)))⁻¹ =
              (2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) *
                (2 : ℝ) ^ (-((δX + δY - 12 / 10) * (b : ℝ) * (I.card : ℝ))) := by
            rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          rw [h2z]
          dsimp only [thresh]
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
          calc (2 : ℝ) ^ (-((b : ℝ) * (I.card : ℝ))) *
                (2 : ℝ) ^ (-(δY * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) *
                ((η ^ 2)⁻¹ * ((2 : ℝ) ^ (-(22 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ)))⁻¹) *
                (2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ)))
              = (η ^ 2)⁻¹ * ((2 : ℝ) ^ (-((b : ℝ) * (I.card : ℝ))) *
                (2 : ℝ) ^ (-(δY * (b : ℝ) * ((I.card : ℝ) + (K.card : ℝ)))) *
                (2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ))) *
                ((2 : ℝ) ^ (-(22 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ)))⁻¹) := by ring
            _ = (η ^ 2)⁻¹ * ((2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) *
                (2 : ℝ) ^ (-((δX + δY - 12 / 10) * (b : ℝ) * (I.card : ℝ)))) := by rw [hcomb]
            _ = _ := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hbi : (0 : ℝ) ≤ (b : ℝ) * (I.card : ℝ) := by positivity
        nlinarith

/-- **Lemma A.2 (`lem:few_non_biased_value`)**: If `X ~ μ` is `δ_X`-dense, `Y ~ ν` is `δ_Y`-dense,
`δ_X + δ_Y ≥ 1.4`, `J.card ≤ n`, `2 ≤ n`, `20 log₂ n ≤ b`, and `η > 0`, then the probability that
`X` is not `η`-biased for `Y` with respect to `K ⊆ J` is at most
`2^(-δ_Y b |K|) / η² · n^(-2)`. -/
theorem few_non_biased_value {ι : Type*} [DecidableEq ι] {n b : ℕ} {J K : Finset ι}
    (hKJ : K ⊆ J) {δX δY η : ℝ} {μ ν : FinDist (J → BitString b)}
    (hJn : J.card ≤ n) (hn : 2 ≤ n) (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    (hμ : μ.IsDense δX) (hν : ν.IsDense δY)
    (hsumδ : (14 / 10 : ℝ) ≤ δX + δY) (hη : 0 < η) :
    μ.probEvent (fun α => ¬IsBiasedValue hKJ η ν α) ≤
      (2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) / η ^ 2 * ((n : ℝ) ^ (-(2 : ℤ))) := by
  classical
  rw [FinDist.probEvent_eq_sum]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Union bound over nonempty `I ⊆ J \ K`.
  let badFor (I : Finset ι) (hIK : I ⊆ J \ K) : Finset (I → BitString b) :=
    Finset.univ.filter fun a =>
      ∃ β : K → BitString b,
        η * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (b : ℝ) * (I.card : ℝ)) <
          |sliceHat (hIK.trans Finset.sdiff_subset) hKJ ν β a|
  have hcover :
      ∑ α : J → BitString b with ¬IsBiasedValue hKJ η ν α, μ.prob α ≤
        ∑ I ∈ (J \ K).powerset.filter Finset.Nonempty,
          ∑ α : J → BitString b with
            (∃ hIK : I ⊆ J \ K,
              FinDist.restrictVec (hIK.trans Finset.sdiff_subset) α ∈ badFor I hIK), μ.prob α := by
    calc ∑ α : J → BitString b with ¬IsBiasedValue hKJ η ν α, μ.prob α
        ≤ ∑ α : J → BitString b,
            ∑ I ∈ (J \ K).powerset.filter Finset.Nonempty,
              if (∃ hIK : I ⊆ J \ K,
                FinDist.restrictVec (hIK.trans Finset.sdiff_subset) α ∈ badFor I hIK)
              then μ.prob α else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun α _ => ?_
          by_cases hnot : ¬IsBiasedValue hKJ η ν α
          · simp only [hnot]
            unfold IsBiasedValue at hnot
            push Not at hnot
            obtain ⟨I, hIK, hIne, β, hlt⟩ := hnot
            have hImem : I ∈ (J \ K).powerset.filter Finset.Nonempty :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIK, hIne⟩
            have hcond : ∃ hIK' : I ⊆ J \ K,
                FinDist.restrictVec (hIK'.trans Finset.sdiff_subset) α ∈ badFor I hIK' :=
              ⟨hIK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, β, hlt⟩⟩
            have hle := Finset.single_le_sum
              (f := fun I => if (∃ hIK : I ⊆ J \ K,
                FinDist.restrictVec (hIK.trans Finset.sdiff_subset) α ∈ badFor I hIK)
                then μ.prob α else 0)
              (fun _ _ => by split_ifs <;> [exact μ.prob_nonneg α; exact le_rfl]) hImem
            simpa [hcond] using hle
          · simp only [hnot]
            exact Finset.sum_nonneg fun _ _ => by
              split_ifs <;> [exact μ.prob_nonneg α; exact le_rfl]
      _ = ∑ I ∈ (J \ K).powerset.filter Finset.Nonempty,
            ∑ α : J → BitString b with
              (∃ hIK : I ⊆ J \ K,
                FinDist.restrictVec (hIK.trans Finset.sdiff_subset) α ∈ badFor I hIK),
              μ.prob α := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => (Finset.sum_filter _ _).symm
  -- Bound each nonempty `I ⊆ J \ K`.
  have hterm (I : Finset ι) (hI : I ∈ (J \ K).powerset.filter Finset.Nonempty) :
      (∑ α : J → BitString b with
        (∃ hIK : I ⊆ J \ K,
          FinDist.restrictVec (hIK.trans Finset.sdiff_subset) α ∈ badFor I hIK), μ.prob α) ≤
      (2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) / η ^ 2 *
        ((2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ))) ^ I.card := by
    have hIK : I ⊆ J \ K := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
    have hIJ : I ⊆ J := hIK.trans Finset.sdiff_subset
    have hdisj : Disjoint I K := Finset.disjoint_of_subset_left hIK Finset.sdiff_disjoint
    have hmarg_eq :
        (∑ α : J → BitString b with
          (∃ hIK' : I ⊆ J \ K,
            FinDist.restrictVec (hIK'.trans Finset.sdiff_subset) α ∈ badFor I hIK'), μ.prob α) =
        ∑ a ∈ badFor I hIK, (μ.marginal hIJ).prob a := by
      simp_rw [FinDist.marginal_prob]
      rw [Finset.sum_filter]
      calc ∑ α : J → BitString b,
            (if (∃ hIK' : I ⊆ J \ K,
              FinDist.restrictVec (hIK'.trans Finset.sdiff_subset) α ∈ badFor I hIK')
             then μ.prob α else 0)
          = ∑ α : J → BitString b,
              if FinDist.restrictVec hIJ α ∈ badFor I hIK then μ.prob α else 0 := by
            refine Finset.sum_congr rfl fun α _ => ?_
            have hiff :
                (∃ hIK' : I ⊆ J \ K,
                  FinDist.restrictVec (hIK'.trans Finset.sdiff_subset) α ∈ badFor I hIK') ↔
                FinDist.restrictVec hIJ α ∈ badFor I hIK := by
              constructor
              · rintro ⟨_, ha⟩; exact ha
              · intro ha; exact ⟨hIK, ha⟩
            simp [hiff]
        _ = ∑ a ∈ badFor I hIK, ∑ α with FinDist.restrictVec hIJ α = a, μ.prob α := by
            rw [← Finset.sum_filter]
            exact (Finset.sum_fiberwise_of_maps_to
              (g := FinDist.restrictVec hIJ)
              (fun _ hα => (Finset.mem_filter.mp hα).2) μ.prob).symm.trans (by
                refine Finset.sum_congr rfl fun a ha => ?_
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext α
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩)
    rw [hmarg_eq]
    exact few_non_biased_value_term hKJ hIJ hdisj hμ hν hsumδ hη (badFor I hIK)
      fun a ha => (Finset.mem_filter.mp ha).2
  -- Combine over nonempty `I ⊆ J \ K`.
  have hr_le : (2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ)) ≤ (n : ℝ) ^ (-(4 : ℤ)) := by
    have hlog : 4 * Real.logb 2 (n : ℝ) ≤ (1 / 5 : ℝ) * (b : ℝ) := by linarith
    have h1 : (2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ)) ≤ (2 : ℝ) ^ (-(4 * Real.logb 2 (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(4 * Real.logb 2 (n : ℝ))) = (n : ℝ) ^ (-(4 : ℤ)) := by
      have hmul : -(4 * Real.logb 2 (n : ℝ)) = Real.logb 2 (n : ℝ) * (-4 : ℝ) := by ring
      rw [hmul, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
      rw [← Real.rpow_intCast]; norm_num
    exact h1.trans_eq h2
  have hcard_le : ((J \ K).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hJn
  have hSr : ((J \ K).card : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ)) ≤ 1 / 2 := by
    have h1 : ((J \ K).card : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ)) ≤
        (n : ℝ) * (n : ℝ) ^ (-(4 : ℤ)) :=
      mul_le_mul hcard_le hr_le (by positivity) (by positivity)
    have h2 : (n : ℝ) * (n : ℝ) ^ (-(4 : ℤ)) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
      field_simp [hn_pos.ne']
    have h3 : (2 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
      linarith
    have h4 : ((n : ℝ) ^ 3)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h3
    linarith
  have hsum_r :
      ∑ I ∈ (J \ K).powerset.filter Finset.Nonempty,
        ((2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ))) ^ I.card ≤ (n : ℝ) ^ (-(2 : ℤ)) := by
    have hsub := sum_nonempty_powerset_rpow_le (J \ K) (by positivity) hSr
    have hbound : 2 * ((J \ K).card : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ)) ≤
        (n : ℝ) ^ (-(2 : ℤ)) := by
      have h1 : 2 * ((J \ K).card : ℝ) * (2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ)) ≤
          2 * (n : ℝ) * (n : ℝ) ^ (-(4 : ℤ)) := by
        have := mul_le_mul hcard_le hr_le (by positivity) (by positivity)
        linarith
      have h2 : 2 * (n : ℝ) * (n : ℝ) ^ (-(4 : ℤ)) ≤ (n : ℝ) ^ (-(2 : ℤ)) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [zpow_neg, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl,
          show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, zpow_natCast]
        have hrew : 2 * (n : ℝ) * ((n : ℝ) ^ 4)⁻¹ = 2 / (n : ℝ) ^ 3 := by
          field_simp [hn_pos.ne']
        rw [hrew, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans h2
    exact hsub.trans hbound
  calc ∑ α : J → BitString b with ¬IsBiasedValue hKJ η ν α, μ.prob α
      ≤ ∑ I ∈ (J \ K).powerset.filter Finset.Nonempty,
          (2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) / η ^ 2 *
            ((2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ))) ^ I.card :=
        hcover.trans (Finset.sum_le_sum hterm)
    _ = (2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) / η ^ 2 *
          ∑ I ∈ (J \ K).powerset.filter Finset.Nonempty,
            ((2 : ℝ) ^ (-(1 / 5 : ℝ) * (b : ℝ))) ^ I.card := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (-(δY * (b : ℝ) * (K.card : ℝ))) / η ^ 2 * (n : ℝ) ^ (-(2 : ℤ)) :=
        mul_le_mul_of_nonneg_left hsum_r (by positivity)

/-! ### Joint Fourier expansion and Lemma A.3 (`lem:bias_is_not_bad`) -/

/-- Exact Fourier expansion of the joint probability `Pr[Y_K = β ∧ G^I(α_I, Y_I) = z]`. -/
private theorem joint_gadget_prob_eq {ι : Type*} [DecidableEq ι] {b : ℕ} {J I K : Finset ι}
    (hIJ : I ⊆ J) (hKJ : K ⊆ J) (ν : FinDist (J → BitString b))
    (α : J → BitString b) (β : K → BitString b) (z : I → Bool) :
    (∑ y : J → BitString b with
        FinDist.restrictVec hKJ y = β ∧
          ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z, ν.prob y) =
      (2 : ℝ) ^ (-(I.card : ℤ)) *
        ((ν.marginal hKJ).prob β +
          ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty,
            chi ℝ S z * (2 : ℝ) ^ (b * (S.image Subtype.val).card) *
              sliceHat ((Finset.image_subset_iff (s := S) (f := Subtype.val) (t := I)).mpr
                (fun i _ => i.2) |>.trans hIJ) hKJ ν β
                (FinDist.restrictVec
                  ((Finset.image_subset_iff (s := S) (f := Subtype.val) (t := I)).mpr
                    (fun i _ => i.2) |>.trans hIJ) α)) := by
  have hind (y : J → BitString b) :
      (if ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z
        then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (-(I.card : ℤ)) *
          ∑ S : Finset I, chi ℝ S z *
            ∏ i ∈ S, signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩)) := by
    have hprod :
        ∏ i : I, (1 + signVal (z i) * signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩))) =
          if ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z
          then (2 : ℝ) ^ I.card else 0 := by
      have hfac (i : I) :
          1 + signVal (z i) * signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩)) =
            if ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩) = z i then (2 : ℝ) else 0 := by
        cases ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩) <;> cases z i <;> norm_num
      simp_rw [hfac]
      rw [Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hiff : (∀ i ∈ (Finset.univ : Finset I),
          ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩) = z i) ↔
          ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z := by
        constructor
        · intro h; exact funext fun i => h i (Finset.mem_univ i)
        · intro h i _; exact congrFun h i
      simp only [hiff]
    have hexp :
        ∏ i : I, (1 + signVal (z i) * signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩))) =
          ∑ S : Finset I, chi ℝ S z *
            ∏ i ∈ S, signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩)) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [chi_eq_prod_signVal, Finset.prod_mul_distrib]
    rw [← hexp, hprod, zpow_neg, zpow_natCast]
    split_ifs
    · exact (inv_mul_cancel₀ (by positivity)).symm
    · simp
  have hfilter_eq :
      (∑ y : J → BitString b with
          FinDist.restrictVec hKJ y = β ∧
            ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z, ν.prob y) =
      ∑ y : J → BitString b with FinDist.restrictVec hKJ y = β,
        ν.prob y *
          (if ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z
            then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : FinDist.restrictVec hKJ y = β <;>
      by_cases h2 : ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z <;>
      simp [h1, h2]
  rw [hfilter_eq]
  simp_rw [hind]
  have hswap :
      (∑ y : J → BitString b with FinDist.restrictVec hKJ y = β,
        ν.prob y * ((2 : ℝ) ^ (-(I.card : ℤ)) *
          ∑ S : Finset I, chi ℝ S z *
            ∏ i ∈ S, signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩)))) =
      (2 : ℝ) ^ (-(I.card : ℤ)) *
        ∑ S : Finset I, chi ℝ S z *
          ∑ y : J → BitString b with FinDist.restrictVec hKJ y = β,
            ν.prob y * ∏ i ∈ S, signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩)) := by
    rw [Finset.mul_sum]
    calc ∑ y : J → BitString b with FinDist.restrictVec hKJ y = β,
            ν.prob y * ((2 : ℝ) ^ (-(I.card : ℤ)) *
              ∑ S : Finset I, chi ℝ S z *
                ∏ i ∈ S, signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩)))
        = ∑ y : J → BitString b with FinDist.restrictVec hKJ y = β,
            ∑ S : Finset I,
              (2 : ℝ) ^ (-(I.card : ℤ)) * (chi ℝ S z *
                (ν.prob y *
                  ∏ i ∈ S, signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩)))) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ S : Finset I,
            (2 : ℝ) ^ (-(I.card : ℤ)) * (chi ℝ S z *
              ∑ y : J → BitString b with FinDist.restrictVec hKJ y = β,
                ν.prob y * ∏ i ∈ S, signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hswap]
  congr 1
  -- Split `S = ∅` from nonempty `S`.
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset I))]
  have hempty :
      chi ℝ (∅ : Finset I) z *
        ∑ y : J → BitString b with FinDist.restrictVec hKJ y = β,
          ν.prob y *
            ∏ i ∈ (∅ : Finset I), signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩)) =
      (ν.marginal hKJ).prob β := by
    simp [FinDist.marginal_prob, chi]
  rw [hempty]
  congr 1
  have herase : (Finset.univ : Finset (Finset I)).erase ∅ =
      (Finset.univ : Finset (Finset I)).filter Finset.Nonempty := by
    ext S; simp [Finset.nonempty_iff_ne_empty]
  rw [herase]
  refine Finset.sum_congr rfl fun S _ => ?_
  set L : Finset ι := S.image Subtype.val
  have hLI : L ⊆ I := Finset.image_subset_iff.mpr fun i _ => i.2
  have hLJ : L ⊆ J := hLI.trans hIJ
  have hprod_eq (y : J → BitString b) :
      ∏ i ∈ S, signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩)) =
        ∏ i : L,
          signVal (ipGadget (FinDist.restrictVec hLJ α i) (FinDist.restrictVec hLJ y i)) := by
    rw [← Finset.prod_coe_sort S]
    refine Fintype.prod_equiv
      { toFun := fun i => ⟨i.1.1, Finset.mem_image_of_mem Subtype.val i.2⟩
        invFun := fun i =>
          ⟨⟨i.1, hLI i.2⟩, by
            obtain ⟨j, hjS, hji⟩ := Finset.mem_image.mp i.2
            have heq : j = ⟨i.1, hLI i.2⟩ := Subtype.ext hji
            exact heq ▸ hjS⟩
        left_inv := fun i => Subtype.ext (Subtype.ext rfl)
        right_inv := fun i => Subtype.ext rfl } _ _ fun i => rfl
  have hinner :
      (∑ y : J → BitString b with FinDist.restrictVec hKJ y = β,
        ν.prob y * ∏ i ∈ S, signVal (ipGadget (α ⟨i.1, hIJ i.2⟩) (y ⟨i.1, hIJ i.2⟩))) =
      (2 : ℝ) ^ (b * L.card) * sliceHat hLJ hKJ ν β (FinDist.restrictVec hLJ α) := by
    simp_rw [hprod_eq]
    rw [sliceHat, ← mul_assoc, ← Int.natCast_mul, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (b * L.card) ≠ 0), one_mul]
    calc ∑ y : J → BitString b with FinDist.restrictVec hKJ y = β,
            ν.prob y * ∏ i : L,
              signVal (ipGadget (FinDist.restrictVec hLJ α i) (FinDist.restrictVec hLJ y i))
        = ∑ γ : L → BitString b,
            ∑ y ∈ (Finset.univ.filter fun y => FinDist.restrictVec hKJ y = β).filter
              (fun y => FinDist.restrictVec hLJ y = γ),
              ν.prob y * ∏ i : L,
                signVal (ipGadget (FinDist.restrictVec hLJ α i) (FinDist.restrictVec hLJ y i)) :=
          (Finset.sum_fiberwise _ _ _).symm
      _ = ∑ γ : L → BitString b,
            sliceMass hLJ hKJ ν β γ *
              ∏ i : L, signVal (ipGadget (FinDist.restrictVec hLJ α i) (γ i)) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [sliceMass, Finset.sum_mul]
          refine Finset.sum_congr ?_ fun y hy => ?_
          · ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          · rw [(Finset.mem_filter.mp hy).2.1]
  rw [hinner]
  dsimp only [L]
  ring

/-- **Lemma A.3 (`lem:bias_is_not_bad`)**: If `Y ~ ν` is `δ_Y`-dense with `δ_Y ≥ 0.99`,
`J.card ≤ n`, `1024 ≤ n`, `20 log₂ n ≤ b`, and `α ∈ Λ^J` is `(1/2)`-biased for `Y` w.r.t.
`K = ∅` and `2^(-(δ_Y / 2.2) b |K|)`-biased for `Y` w.r.t. every nonempty `K ⊆ J`, then `α` is
not `0.44`-bad for `Y`. -/
theorem bias_is_not_bad {ι : Type*} [DecidableEq ι] {n b : ℕ} {J : Finset ι}
    {δY : ℝ} {ν : FinDist (J → BitString b)} {α : J → BitString b}
    (hJn : J.card ≤ n) (hn : 1024 ≤ n) (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    (hν : ν.IsDense δY) (hδY : (99 / 100 : ℝ) ≤ δY)
    (hbias0 : IsBiasedValue (Finset.empty_subset J) (1 / 2) ν α)
    (hbiasK : ∀ (K : Finset ι) (hKJ : K ⊆ J), K.Nonempty →
      IsBiasedValue hKJ ((2 : ℝ) ^ (-(δY / (22 / 10) * (b : ℝ) * (K.card : ℝ)))) ν α) :
    ¬IsBadValue (44 / 100 : ℝ) ν α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1024 : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb200 : (200 : ℝ) ≤ (b : ℝ) := by
    have hlog10 : (10 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (10 : ℝ) = 1024 := by norm_num
      linarith
    linarith
  have hr_le : (2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℤ)) := by
    have hlog : 2 * Real.logb 2 (n : ℝ) ≤ (1 / 10 : ℝ) * (b : ℝ) := by linarith
    have h1 : (2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ)) ≤ (2 : ℝ) ^ (-(2 * Real.logb 2 (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(2 * Real.logb 2 (n : ℝ))) = (n : ℝ) ^ (-(2 : ℤ)) := by
      have hmul : -(2 * Real.logb 2 (n : ℝ)) = Real.logb 2 (n : ℝ) * (-2 : ℝ) := by ring
      rw [hmul, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos, ← Real.rpow_intCast]
      norm_num
    exact h1.trans_eq h2
  -- Key sum bound: for any `I ⊆ J`, `∑_{∅ ≠ S : Finset I} 2^(-0.1 b |S|) ≤ 1`.
  have hsum_tail (I : Finset ι) (hIJ : I ⊆ J) :
      ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty,
        ((2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ))) ^ S.card ≤ 1 := by
    have heqv :
        ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty,
          ((2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ))) ^ S.card =
        ∑ L ∈ I.powerset.filter Finset.Nonempty,
          ((2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ))) ^ L.card := by
      refine Finset.sum_bij (fun S _ => S.image Subtype.val) ?_ ?_ ?_ ?_
      · intro S hS
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.image_subset_iff.mpr fun i _ => i.2),
            (Finset.mem_filter.mp hS).2.image _⟩
      · intro S₁ _ S₂ _ heq
        ext i
        have hmem := congrArg (fun t => i.1 ∈ t) heq
        have h1 : i.1 ∈ S₁.image Subtype.val ↔ i ∈ S₁ := by
          simp only [Finset.mem_image]
          exact ⟨fun ⟨j, hj, hji⟩ => (Subtype.ext hji) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
        have h2 : i.1 ∈ S₂.image Subtype.val ↔ i ∈ S₂ := by
          simp only [Finset.mem_image]
          exact ⟨fun ⟨j, hj, hji⟩ => (Subtype.ext hji) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
        rw [← h1, ← h2, hmem]
      · intro L hL
        have hLI : L ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1
        refine ⟨L.attach.map ⟨fun i => ⟨i.1, hLI i.2⟩,
          fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hL).2.attach.map⟩
        · ext x; simp only [Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ha
          · intro hx; exact ⟨⟨x, hLI hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      · intro S _
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rw [heqv]
    have hIn : (I.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_card hIJ).trans hJn
    have hIr : (I.card : ℝ) * (2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ)) ≤ 1 / 2 := by
      have h1 : (I.card : ℝ) * (2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ)) ≤
          (n : ℝ) * (n : ℝ) ^ (-(2 : ℤ)) :=
        mul_le_mul hIn hr_le (by positivity) (by positivity)
      have h2 : (n : ℝ) * (n : ℝ) ^ (-(2 : ℤ)) = (n : ℝ)⁻¹ := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]; field_simp [hn_pos.ne']
      have h3 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      linarith
    have hsub := sum_nonempty_powerset_rpow_le I (by positivity) hIr
    linarith
  -- Helper lower bound `2^(-(|I| + 1)) ≤ gadgetEventProb hIJ ν α z` for any `I ⊆ J` and `z`.
  let emptyVec : (∅ : Finset ι) → BitString b := fun i => (Finset.notMem_empty i.1 i.2).elim
  have hprob_lower (I : Finset ι) (hIJ : I ⊆ J) (z : I → Bool) :
      (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ≤ gadgetEventProb hIJ ν α z := by
    have hprob_eq : gadgetEventProb hIJ ν α z =
        ∑ y : J → BitString b with
          FinDist.restrictVec (Finset.empty_subset J) y = emptyVec ∧
            ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z, ν.prob y := by
      rw [gadgetEventProb, FinDist.map_prob]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨funext fun i => (Finset.notMem_empty i.1 i.2).elim, h⟩, fun h => h.2⟩
    rw [hprob_eq, joint_gadget_prob_eq]
    have hmarg0 : (ν.marginal (Finset.empty_subset J)).prob emptyVec = 1 := by
      rw [FinDist.marginal_prob]
      have hall : (Finset.univ.filter fun y : J → BitString b =>
          FinDist.restrictVec (Finset.empty_subset J) y = emptyVec) = Finset.univ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact funext fun i => (Finset.notMem_empty i.1 i.2).elim
      rw [hall, ν.sum_prob]
    rw [hmarg0]
    let term0 (S : Finset I) : ℝ :=
      chi ℝ S z * (2 : ℝ) ^ (b * (S.image Subtype.val).card) *
        sliceHat ((Finset.image_subset_iff (s := S) (f := Subtype.val) (t := I)).mpr
          (fun i _ => i.2) |>.trans hIJ) (Finset.empty_subset J) ν emptyVec
          (FinDist.restrictVec
            ((Finset.image_subset_iff (s := S) (f := Subtype.val) (t := I)).mpr
              (fun i _ => i.2) |>.trans hIJ) α)
    have hbound_sum :
        |∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty, term0 S| ≤ 1 / 2 := by
      calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty, |term0 S| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty,
            (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ))) ^ S.card := by
          refine Finset.sum_le_sum fun S hS => ?_
          dsimp only [term0]
          set L : Finset ι := S.image Subtype.val
          have hLcard : L.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
          have hLsub : L ⊆ J \ ∅ := by
            rw [Finset.sdiff_empty]
            exact (Finset.image_subset_iff.mpr fun i _ => i.2).trans hIJ
          have hLne : L.Nonempty := (Finset.mem_filter.mp hS).2.image _
          have hhat := hbias0 L hLsub hLne emptyVec
          rw [abs_mul, abs_mul, BitString.abs_chi, one_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (b * L.card))]
          calc (2 : ℝ) ^ (b * L.card) * |sliceHat _ _ _ _ _|
              ≤ (2 : ℝ) ^ (b * L.card) *
                  ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (b : ℝ) * (L.card : ℝ))) :=
                mul_le_mul_of_nonneg_left hhat (by positivity)
            _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ))) ^ S.card := by
                rw [← hLcard, ← Real.rpow_natCast ((2 : ℝ) ^ _),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_natCast (2 : ℝ), Nat.cast_mul, mul_left_comm,
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 2; ring
        _ = (1 / 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty,
              ((2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ))) ^ S.card := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left (hsum_tail I hIJ) (by norm_num)
        _ = 1 / 2 := mul_one _
    have hinner_ge : (1 / 2 : ℝ) ≤
        1 + ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty, term0 S := by
      linarith [(abs_le.mp hbound_sum).1]
    have hpow_eq : (2 : ℝ) ^ (-((I.card : ℝ) + 1)) = (2 : ℝ) ^ (-(I.card : ℤ)) * (1 / 2) := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast,
        show -((I.card : ℝ) + 1) = -(I.card : ℝ) + (-1 : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left hinner_ge (by positivity)
  -- Now prove `¬IsBadValue (44 / 100) ν α`.
  rintro ⟨I, hIJ, z, hlt | ⟨hpos, hnotdense⟩⟩
  · linarith [hprob_lower I hIJ z]
  · have hprob_ge : (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ≤ gadgetEventProb hIJ ν α z :=
      hprob_lower I hIJ z
    apply hnotdense
    intro K hKsub β
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
      exact FinDist.prob_le_one _ _
    have hKJ : K ⊆ J := hKsub.trans Finset.sdiff_subset
    have hIK_disj : Disjoint I K := Finset.disjoint_of_subset_right hKsub Finset.disjoint_sdiff
    -- Express conditional marginal as `jointProb / gadgetEventProb`.
    have hcond_eq :
        (((ν.cond (fun y => ipGadgetOn I (FinDist.restrictVec hIJ α)
            (FinDist.restrictVec hIJ y)) z hpos).marginal Finset.sdiff_subset).marginal hKsub).prob
          β =
        (∑ y : J → BitString b with
            FinDist.restrictVec hKJ y = β ∧
              ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z,
            ν.prob y) /
          gadgetEventProb hIJ ν α z := by
      have hmarg2 :
          ((ν.cond (fun y => ipGadgetOn I (FinDist.restrictVec hIJ α)
            (FinDist.restrictVec hIJ y)) z hpos).marginal Finset.sdiff_subset).marginal hKsub =
          (ν.cond (fun y => ipGadgetOn I (FinDist.restrictVec hIJ α)
            (FinDist.restrictVec hIJ y)) z hpos).marginal hKJ :=
        FinDist.marginal_marginal hKsub Finset.sdiff_subset _
      rw [hmarg2, FinDist.marginal_prob, Finset.sum_div, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcp := FinDist.cond_prob ν
        (fun y => ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y)) z hpos y
      rw [← gadgetEventProb_eq_map] at hcp
      by_cases h1 : FinDist.restrictVec hKJ y = β <;>
        by_cases h2 : ipGadgetOn I (FinDist.restrictVec hIJ α) (FinDist.restrictVec hIJ y) = z <;>
        simp [h1, h2, hcp]
    rw [hcond_eq, joint_gadget_prob_eq]
    -- Bound the numerator using `hbiasK K hKJ hKne` and `hν K hKJ β`.
    set ηK : ℝ := (2 : ℝ) ^ (-(δY / (22 / 10) * (b : ℝ) * (K.card : ℝ)))
    have hηK_pos : 0 < ηK := by positivity
    have hmarg_le : (ν.marginal hKJ).prob β ≤ ηK := by
      refine (hν K hKJ β).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hbk : (0 : ℝ) ≤ (b : ℝ) * (K.card : ℝ) := by positivity
      have hδpos : 0 ≤ δY := by linarith
      nlinarith
    let termK (S : Finset I) : ℝ :=
      chi ℝ S z * (2 : ℝ) ^ (b * (S.image Subtype.val).card) *
        sliceHat ((Finset.image_subset_iff (s := S) (f := Subtype.val) (t := I)).mpr
          (fun i _ => i.2) |>.trans hIJ) hKJ ν β
          (FinDist.restrictVec
            ((Finset.image_subset_iff (s := S) (f := Subtype.val) (t := I)).mpr
              (fun i _ => i.2) |>.trans hIJ) α)
    have hsum_K_le :
        ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty, termK S ≤ ηK := by
      calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty, |termK S| :=
            Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty,
            ηK * ((2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ))) ^ S.card := by
          refine Finset.sum_le_sum fun S hS => ?_
          dsimp only [termK]
          set L : Finset ι := S.image Subtype.val
          have hLcard : L.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
          have hLI : L ⊆ I := Finset.image_subset_iff.mpr fun i _ => i.2
          have hLsub : L ⊆ J \ K :=
            Finset.subset_sdiff.mpr ⟨hLI.trans hIJ, Finset.disjoint_of_subset_left hLI hIK_disj⟩
          have hLne : L.Nonempty := (Finset.mem_filter.mp hS).2.image _
          have hhat := hbiasK K hKJ hKne L hLsub hLne β
          rw [abs_mul, abs_mul, BitString.abs_chi, one_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (b * L.card))]
          calc (2 : ℝ) ^ (b * L.card) * |sliceHat _ _ _ _ _|
              ≤ (2 : ℝ) ^ (b * L.card) *
                  (ηK * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (b : ℝ) * (L.card : ℝ))) :=
                mul_le_mul_of_nonneg_left hhat (by positivity)
            _ = ηK * ((2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ))) ^ S.card := by
                rw [← hLcard, ← Real.rpow_natCast ((2 : ℝ) ^ _),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_natCast (2 : ℝ), Nat.cast_mul, mul_left_comm,
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 2; ring
        _ = ηK * ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty,
              ((2 : ℝ) ^ (-(1 / 10 : ℝ) * (b : ℝ))) ^ S.card := (Finset.mul_sum _ _ _).symm
        _ ≤ ηK * 1 := mul_le_mul_of_nonneg_left (hsum_tail I hIJ) hηK_pos.le
        _ = ηK := mul_one _
    have hnum_le :
        (2 : ℝ) ^ (-(I.card : ℤ)) *
          ((ν.marginal hKJ).prob β +
            ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty, termK S) ≤
        (2 : ℝ) ^ (-(I.card : ℤ)) * (2 * ηK) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have hdiv_le :
        (2 : ℝ) ^ (-(I.card : ℤ)) * (2 * ηK) / (2 : ℝ) ^ (-((I.card : ℝ) + 1)) = 4 * ηK := by
      have hden : (2 : ℝ) ^ (-((I.card : ℝ) + 1)) = (2 : ℝ) ^ (-(I.card : ℤ)) * (1 / 2) := by
        rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast,
          show -((I.card : ℝ) + 1) = -(I.card : ℝ) + (-1 : ℝ) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hden]
      have hne : (2 : ℝ) ^ (-(I.card : ℤ)) ≠ 0 := by positivity
      field_simp [hne]
      ring
    calc _ ≤ (2 : ℝ) ^ (-(I.card : ℤ)) * (2 * ηK) / gadgetEventProb hIJ ν α z :=
          div_le_div_of_nonneg_right hnum_le hpos.le
      _ ≤ (2 : ℝ) ^ (-(I.card : ℤ)) * (2 * ηK) / (2 : ℝ) ^ (-((I.card : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprob_ge
      _ = 4 * ηK := hdiv_le
      _ ≤ (2 : ℝ) ^ (-((44 / 100 : ℝ) * (b : ℝ) * (K.card : ℝ))) := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h4, show ηK = (2 : ℝ) ^ (-(δY / (22 / 10) * (b : ℝ) * (K.card : ℝ))) from rfl,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hK1 : (1 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hKne
          have hbk : (200 : ℝ) ≤ (b : ℝ) * (K.card : ℝ) := by nlinarith
          nlinarith

/-! ### Lemma 4.5 (`lem:few_bad_value`, [CFKMP19, Theorem 7]) -/

/-- **Lemma 4.5 (`lem:few_bad_value`, [CFKMP19, Theorem 7])**: Let `J` be a coordinate set with
`|J| ≤ n`, `1024 ≤ n`, and `b ≥ 20 log₂ n`. If `X ~ μ` is `δ_X`-dense and `Y ~ ν` is `δ_Y`-dense
with `δ_X + δ_Y ≥ 1.4` and `δ_Y ≥ 0.99`, then the probability that `X` takes a value that is
`0.44`-bad for `Y` is at most `1 / n`. -/
theorem few_bad_value {ι : Type*} [DecidableEq ι] {n b : ℕ} {J : Finset ι}
    {δX δY : ℝ} {μ ν : FinDist (J → BitString b)}
    (hJn : J.card ≤ n) (hn : 1024 ≤ n) (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    (hμ : μ.IsDense δX) (hν : ν.IsDense δY)
    (hsumδ : (14 / 10 : ℝ) ≤ δX + δY) (hδY : (99 / 100 : ℝ) ≤ δY) :
    μ.probEvent (fun α => IsBadValue (44 / 100 : ℝ) ν α) ≤ (n : ℝ)⁻¹ := by
  classical
  rw [FinDist.probEvent_eq_sum]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1024 : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Union bound over `K = ∅` and all nonempty `K ⊆ J`.
  let ηOf (K : Finset ι) : ℝ :=
    if K = ∅ then 1 / 2
    else (2 : ℝ) ^ (-(δY / (22 / 10) * (b : ℝ) * (K.card : ℝ)))
  have hcover :
      ∑ α : J → BitString b with IsBadValue (44 / 100 : ℝ) ν α, μ.prob α ≤
        (∑ α : J → BitString b with ¬IsBiasedValue (Finset.empty_subset J) (1 / 2) ν α, μ.prob α) +
        ∑ K ∈ J.powerset.filter Finset.Nonempty,
          ∑ α : J → BitString b with
            (∃ hKJ : K ⊆ J, ¬IsBiasedValue hKJ (ηOf K) ν α), μ.prob α := by
    calc ∑ α : J → BitString b with IsBadValue (44 / 100 : ℝ) ν α, μ.prob α
        ≤ ∑ α : J → BitString b,
            ((if ¬IsBiasedValue (Finset.empty_subset J) (1 / 2) ν α then μ.prob α else 0) +
              ∑ K ∈ J.powerset.filter Finset.Nonempty,
                if (∃ hKJ : K ⊆ J, ¬IsBiasedValue hKJ (ηOf K) ν α) then μ.prob α else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun α _ => ?_
          by_cases hbad : IsBadValue (44 / 100 : ℝ) ν α
          · simp only [hbad, ↓reduceIte]
            by_cases hb0 : IsBiasedValue (Finset.empty_subset J) (1 / 2) ν α
            · have hex : ∃ (K : Finset ι) (hKJ : K ⊆ J), K.Nonempty ∧
                  ¬IsBiasedValue hKJ (ηOf K) ν α := by
                by_contra hall
                push Not at hall
                exact bias_is_not_bad hJn hn hb hν hδY hb0 (fun K hKJ hKne => by
                  simpa [ηOf, hKne.ne_empty] using hall K hKJ hKne) hbad
              obtain ⟨K, hKJ, hKne, hnotK⟩ := hex
              have hKmem : K ∈ J.powerset.filter Finset.Nonempty :=
                Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKJ, hKne⟩
              have hle := Finset.single_le_sum
                (f := fun K => if (∃ hKJ : K ⊆ J, ¬IsBiasedValue hKJ (ηOf K) ν α)
                  then μ.prob α else 0)
                (fun _ _ => by split_ifs <;> [exact μ.prob_nonneg α; exact le_rfl]) hKmem
              have hcond : ∃ hKJ' : K ⊆ J, ¬IsBiasedValue hKJ' (ηOf K) ν α := ⟨hKJ, hnotK⟩
              simp only [hb0, not_true_eq_false, ↓reduceIte, zero_add]
              simpa [hcond] using hle
            · simp only [hb0, not_false_eq_true, ↓reduceIte]
              have hnonneg : (0 : ℝ) ≤ ∑ K ∈ J.powerset.filter Finset.Nonempty,
                  if (∃ hKJ : K ⊆ J, ¬IsBiasedValue hKJ (ηOf K) ν α) then μ.prob α else 0 :=
                Finset.sum_nonneg fun _ _ => by
                  split_ifs <;> [exact μ.prob_nonneg α; exact le_rfl]
              linarith
          · simp only [hbad, ↓reduceIte]
            refine add_nonneg ?_ (Finset.sum_nonneg fun _ _ => ?_)
            · split_ifs <;> [exact le_rfl; exact μ.prob_nonneg α]
            · split_ifs <;> [exact μ.prob_nonneg α; exact le_rfl]
      _ = (∑ α : J → BitString b with ¬IsBiasedValue (Finset.empty_subset J) (1 / 2) ν α,
            μ.prob α) +
          ∑ K ∈ J.powerset.filter Finset.Nonempty,
            ∑ α : J → BitString b with (∃ hKJ : K ⊆ J, ¬IsBiasedValue hKJ (ηOf K) ν α),
              μ.prob α := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun K _ => (Finset.sum_filter _ _).symm
  have h0_bound :
      (∑ α : J → BitString b with ¬IsBiasedValue (Finset.empty_subset J) (1 / 2) ν α, μ.prob α) ≤
        4 * (n : ℝ) ^ (-(2 : ℤ)) := by
    have h := few_non_biased_value (Finset.empty_subset J) hJn (by omega) hb hμ hν hsumδ
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [FinDist.probEvent_eq_sum] at h
    have hrhs : (2 : ℝ) ^ (-(δY * (b : ℝ) * ((∅ : Finset ι).card : ℝ))) / (1 / 2 : ℝ) ^ 2 *
        (n : ℝ) ^ (-(2 : ℤ)) = 4 * (n : ℝ) ^ (-(2 : ℤ)) := by norm_num
    exact h.trans_eq hrhs
  -- Bound each nonempty `K ⊆ J`.
  have hK_bound (K : Finset ι) (hK : K ∈ J.powerset.filter Finset.Nonempty) :
      (∑ α : J → BitString b with (∃ hKJ : K ⊆ J, ¬IsBiasedValue hKJ (ηOf K) ν α), μ.prob α) ≤
        ((2 : ℝ) ^ (-(9 / 100 : ℝ) * (b : ℝ))) ^ K.card * (n : ℝ) ^ (-(2 : ℤ)) := by
    have hKJ : K ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    have hKne : K.Nonempty := (Finset.mem_filter.mp hK).2
    have hfilt_eq :
        (∑ α : J → BitString b with (∃ hKJ' : K ⊆ J, ¬IsBiasedValue hKJ' (ηOf K) ν α),
          μ.prob α) =
        ∑ α : J → BitString b with ¬IsBiasedValue hKJ (ηOf K) ν α, μ.prob α := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hKJ, h⟩⟩
    rw [hfilt_eq]
    have hη_eq : ηOf K = (2 : ℝ) ^ (-(δY / (22 / 10) * (b : ℝ) * (K.card : ℝ))) := by
      simp [ηOf, hKne.ne_empty]
    have hη_pos : 0 < ηOf K := by rw [hη_eq]; positivity
    have h := few_non_biased_value hKJ hJn (by omega) hb hμ hν hsumδ hη_pos
    rw [FinDist.probEvent_eq_sum] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hη_eq, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hbk : (0 : ℝ) ≤ (b : ℝ) * (K.card : ℝ) := by positivity
    push_cast
    nlinarith
  -- Bound the sum over nonempty `K ⊆ J` by `1 * n^(-2)`.
  have hr_le : (2 : ℝ) ^ (-(9 / 100 : ℝ) * (b : ℝ)) ≤ (n : ℝ) ^ (-(18 / 10 : ℝ)) := by
    have hlog : (18 / 10 : ℝ) * Real.logb 2 (n : ℝ) ≤ (9 / 100 : ℝ) * (b : ℝ) := by linarith
    have h1 : (2 : ℝ) ^ (-(9 / 100 : ℝ) * (b : ℝ)) ≤
        (2 : ℝ) ^ (-((18 / 10 : ℝ) * Real.logb 2 (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-((18 / 10 : ℝ) * Real.logb 2 (n : ℝ))) =
        (n : ℝ) ^ (-(18 / 10 : ℝ)) := by
      have hmul : -((18 / 10 : ℝ) * Real.logb 2 (n : ℝ)) =
          Real.logb 2 (n : ℝ) * (-(18 / 10 : ℝ)) := by ring
      rw [hmul, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    exact h1.trans_eq h2
  have hJr : (J.card : ℝ) * (2 : ℝ) ^ (-(9 / 100 : ℝ) * (b : ℝ)) ≤ 1 / 2 := by
    have hJnR : (J.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hJn
    have h1 : (J.card : ℝ) * (2 : ℝ) ^ (-(9 / 100 : ℝ) * (b : ℝ)) ≤
        (n : ℝ) * (n : ℝ) ^ (-(18 / 10 : ℝ)) :=
      mul_le_mul hJnR hr_le (by positivity) (by positivity)
    have h2 : (n : ℝ) * (n : ℝ) ^ (-(18 / 10 : ℝ)) = (n : ℝ) ^ (-(8 / 10 : ℝ)) := by
      calc (n : ℝ) * (n : ℝ) ^ (-(18 / 10 : ℝ))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(18 / 10 : ℝ)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + -(18 / 10 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (-(8 / 10 : ℝ)) := by congr 1; norm_num
    have h3 : (n : ℝ) ^ (-(8 / 10 : ℝ)) ≤ (1024 : ℝ) ^ (-(8 / 10 : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by norm_num) hn1024 (by norm_num))
    have h4 : (1024 : ℝ) ^ (-(8 / 10 : ℝ)) ≤ 1 / 2 := by
      have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
      rw [h1024, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hsum_K :
      ∑ K ∈ J.powerset.filter Finset.Nonempty,
        ((2 : ℝ) ^ (-(9 / 100 : ℝ) * (b : ℝ))) ^ K.card ≤ 1 := by
    have hsub := sum_nonempty_powerset_rpow_le J (by positivity) hJr
    linarith
  calc ∑ α : J → BitString b with IsBadValue (44 / 100 : ℝ) ν α, μ.prob α
      ≤ 4 * (n : ℝ) ^ (-(2 : ℤ)) +
          ∑ K ∈ J.powerset.filter Finset.Nonempty,
            ((2 : ℝ) ^ (-(9 / 100 : ℝ) * (b : ℝ))) ^ K.card * (n : ℝ) ^ (-(2 : ℤ)) :=
        hcover.trans (add_le_add h0_bound (Finset.sum_le_sum hK_bound))
    _ = (4 + ∑ K ∈ J.powerset.filter Finset.Nonempty,
            ((2 : ℝ) ^ (-(9 / 100 : ℝ) * (b : ℝ))) ^ K.card) * (n : ℝ) ^ (-(2 : ℤ)) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (4 + 1) * (n : ℝ) ^ (-(2 : ℤ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (n : ℝ)⁻¹ := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
        have hsq : (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := sq (n : ℝ)
        rw [hsq, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith

end Papers.arxiv_2511_17227

