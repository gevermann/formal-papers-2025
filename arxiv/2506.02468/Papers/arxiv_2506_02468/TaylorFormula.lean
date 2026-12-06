module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puja Sonawane, A. Sathish Kumar, "On
   Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces",
   arXiv:2506.02468, https://arxiv.org/abs/2506.02468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02468.SpacesAndDerivatives
public import Mathlib.Analysis.Calculus.TaylorIntegral

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Multivariate Taylor Formula on `ℝ × EuclideanSpace ℝ (Fin d)`

Multi-index Taylor polynomials (`taylorHomogTerm`, `taylorPoly`), multinomial expansion of
`iteratedFDeriv` (`iteratedFDeriv_apply_const_eq_sum`), Taylor integral remainder formulas
(`taylor_integral_eq`, `taylorPoly_sub_self_eq`, `taylor_integral_top_eq`), remainder bounds on
`IsMixedCu` and `IsMixedCb` (`abs_taylorPoly_sub_self_le`,
`IsMixedCb.abs_taylorPoly_sub_self_le_succ`), and mixed partials of `taylorPoly`
(`contDiff_taylorPoly`, `fderiv_taylorPoly_fst`, `fderiv_taylorPoly_snd`,
`mixedPartial_taylorPoly`).

Supports `main.tex` (Sections 2–3). Source discrepancies: None.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped Nat ContDiff

namespace Papers.arxiv_2506_02468

private abbrev multiBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.range (m + 1))

section TaylorPolynomial

/-- Homogeneous degree-`k` term of the multivariate Taylor polynomial of `f` at `u` and `x`. -/
@[nolint defsWithUnderscore]
def taylorHomogTerm (d k : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (k + 1)),
    if l + multiAbs j = k then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) * mixedPartial l j f u *
      (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j else 0

/-- Order-`n` multi-index Taylor polynomial of `f` centered at `u`, evaluated at `x`. -/
@[nolint defsWithUnderscore]
def taylorPoly (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
    if l + multiAbs j ≤ n then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) * mixedPartial l j f u *
      (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j else 0

/-- Definitional unfolding of `taylorHomogTerm`. -/
theorem taylorHomogTerm_def (d k : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) : taylorHomogTerm d k f u x =
      ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (k + 1)),
        if l + multiAbs j = k then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) * mixedPartial l j f u *
          (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j else 0 := by rfl

/-- Definitional unfolding of `taylorPoly`. -/
theorem taylorPoly_def (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) : taylorPoly d n f u x =
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
        if l + multiAbs j ≤ n then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) * mixedPartial l j f u *
          (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j else 0 := by rfl

private lemma multiAbs_eq_zero_iff {d : ℕ} {j : Fin d → ℕ} : multiAbs j = 0 ↔ j = 0 :=
  ⟨fun h ↦ funext fun i ↦ Nat.eq_zero_of_le_zero ((le_multiAbs j i).trans_eq h),
   fun h ↦ by simp [h]⟩

private lemma sum_box_zero {d : ℕ} (g : ℕ → (Fin d → ℕ) → ℝ) :
    ∑ l ∈ Finset.range 1, ∑ j ∈ multiBox d 0, (if l + multiAbs j = 0 then g l j else 0) =
      g 0 0 := by
  rw [Finset.range_one, Finset.sum_singleton, Finset.sum_eq_single (0 : Fin d → ℕ)]
  exacts [by simp, fun j _ hj ↦ ite_eq_right fun h ↦ absurd (multiAbs_eq_zero_iff.1 (by omega)) hj,
    fun h0 ↦ absurd (Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_range.2 Nat.zero_lt_one) h0]

private lemma sum_piFinset_mono {d m M : ℕ} (hm : m ≤ M) {P : (Fin d → ℕ) → Prop} [DecidablePred P]
    (hP : ∀ j, P j → multiAbs j ≤ m) (g : (Fin d → ℕ) → ℝ) :
    ∑ j ∈ multiBox d M, (if P j then g j else 0) = ∑ j ∈ multiBox d m, (if P j then g j else 0) :=
  (Finset.sum_subset (Fintype.piFinset_subset _ _ fun _ ↦ Finset.range_mono (Nat.succ_le_succ hm))
    fun j _ hj ↦ ite_eq_right fun h ↦ absurd (Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2
      (lt_of_le_of_lt ((le_multiAbs j i).trans (hP j h)) (by omega))) hj).symm

private lemma sum_box_mono {d m M : ℕ} (hm : m ≤ M) {P : ℕ → (Fin d → ℕ) → Prop}
    [∀ l j, Decidable (P l j)] (hP : ∀ l j, P l j → l + multiAbs j ≤ m) (g : ℕ → (Fin d → ℕ) → ℝ) :
    ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M, (if P l j then g l j else 0) =
      ∑ l ∈ Finset.range (m + 1), ∑ j ∈ multiBox d m, (if P l j then g l j else 0) :=
  (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun _ _ hl ↦ Finset.sum_eq_zero
    fun _ _ ↦ ite_eq_right fun h ↦ absurd (Finset.mem_range.2 (by have := hP _ _ h; omega)) hl
      ).symm.trans (Finset.sum_congr rfl fun _ _ ↦
        sum_piFinset_mono hm (fun j h ↦ by have := hP _ _ h; omega) _)

/-- Zeroth homogeneous Taylor term equals `f u`. -/
@[simp] theorem taylorHomogTerm_zero (d : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) : taylorHomogTerm d 0 f u x = f u := by
  rw [taylorHomogTerm_def, sum_box_zero]; simp

/-- Zeroth-order Taylor polynomial equals `f u`. -/
@[simp] theorem taylorPoly_zero (d : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) : taylorPoly d 0 f u x = f u := by
  simp only [taylorPoly_def, Nat.le_zero]; rw [sum_box_zero]; simp

/-- Decomposition of the order-`n` Taylor polynomial into homogeneous layers `0, ..., n`. -/
theorem taylorPoly_eq_sum_taylorHomogTerm (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    taylorPoly d n f u x = ∑ k ∈ Finset.range (n + 1), taylorHomogTerm d k f u x := by
  let T l j : ℝ := (1 / ((l ! : ℝ) * (multiFact j : ℝ))) * mixedPartial l j f u *
    (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j
  have hsplit l j : (if l + multiAbs j ≤ n then T l j else 0) =
      ∑ k ∈ Finset.range (n + 1), (if l + multiAbs j = k then T l j else 0) := by simp
  rw [taylorPoly_def]; change (∑ l ∈ Finset.range (n + 1),
    ∑ j ∈ multiBox d n, if l + multiAbs j ≤ n then T l j else 0) = _
  simp_rw [hsplit]; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk ↦
    sum_box_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (fun _ _ h ↦ h.le) T

/-- Stepping the order of `taylorPoly` by one adds the homogeneous layer `taylorHomogTerm`. -/
theorem taylorPoly_succ (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    taylorPoly d (n + 1) f u x = taylorPoly d n f u x + taylorHomogTerm d (n + 1) f u x := by
  rw [taylorPoly_eq_sum_taylorHomogTerm, Finset.sum_range_succ, ← taylorPoly_eq_sum_taylorHomogTerm]

/-- Additivity of `taylorPoly` for `C^n` functions. -/
theorem taylorPoly_add {d n : ℕ} {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    taylorPoly d n (f + g) u x = taylorPoly d n f u x + taylorPoly d n g u x := by
  simp only [taylorPoly_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h <;> [rw [mixedPartial_fun_add l j hf hg (by exact_mod_cast h), Pi.add_apply];
    skip] <;> ring

/-- Scalar linearity of `taylorPoly` for `C^n` functions. -/
theorem taylorPoly_const_smul {d n : ℕ} (c : ℝ) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    taylorPoly d n (c • f) u x = c * taylorPoly d n f u x := by
  simp only [taylorPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h <;> [rw [mixedPartial_const_smul l j c hf (by exact_mod_cast h), Pi.smul_apply,
    smul_eq_mul]; skip] <;> ring

/-- Subtractivity of `taylorPoly` for `C^n` functions. -/
theorem taylorPoly_sub {d n : ℕ} {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    taylorPoly d n (f - g) u x = taylorPoly d n f u x - taylorPoly d n g u x := by
  simp only [taylorPoly_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h <;> [rw [mixedPartial_sub l j hf hg (by exact_mod_cast h), Pi.sub_apply];
    skip] <;> ring

end TaylorPolynomial

section MultinomialAndIntegral

private lemma add_single_sub_single {d : ℕ} (j : Fin d → ℕ) (i : Fin d) :
    j + Pi.single i 1 - Pi.single i 1 = j := by ext m; by_cases hm : m = i <;> simp [hm]

private lemma sub_single_add_single {d : ℕ} {j : Fin d → ℕ} {i : Fin d} (hj : j i ≠ 0) :
    j - Pi.single i 1 + Pi.single i 1 = j := by
  ext m; by_cases hm : m = i <;> simp [hm, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]

private lemma multiFact_add_single {d : ℕ} (j : Fin d → ℕ) (i : Fin d) :
    multiFact (j + Pi.single i 1) = multiFact j * (j i + 1) := by
  simp only [multiFact_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ]
  rw [Finset.prod_congr rfl fun m hm ↦ by
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hm), add_zero]]; ring

private lemma multiFact_sub_single {d : ℕ} {j : Fin d → ℕ} {i : Fin d} (hj : j i ≠ 0) :
    multiFact j = multiFact (j - Pi.single i 1) * j i := by
  conv_lhs => rw [← sub_single_add_single hj]
  rw [multiFact_add_single, Pi.sub_apply, Pi.single_eq_same,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]

private lemma sum_box_shift_fst {d m : ℕ} (P Q : ℕ → (Fin d → ℕ) → Prop)
    [∀ l j, Decidable (P l j)] [∀ l j, Decidable (Q l j)]
    (hP : ∀ l j, P l j → multiAbs j ≤ m) (hPQ : ∀ l j, P l j ↔ Q (l + 1) j)
    (G : ℕ → (Fin d → ℕ) → ℝ) :
    ∑ l ∈ Finset.range (m + 1), ∑ j ∈ multiBox d m, (if P l j then G (l + 1) j else 0) =
    ∑ l' ∈ Finset.range (m + 2), ∑ j ∈ multiBox d (m + 1),
      if Q l' j then (if l' = 0 then 0 else G l' j) else 0 := by
  symm; rw [Finset.sum_range_succ',
    Finset.sum_eq_zero (fun _ _ ↦ by simp : ∀ j ∈ multiBox d (m + 1), _ = (0 : ℝ)), add_zero]
  refine Finset.sum_congr rfl fun l _ ↦ (sum_piFinset_mono (Nat.le_succ m)
    (fun j h ↦ hP l j ((hPQ l j).2 h)) _).trans (Finset.sum_congr rfl fun j _ ↦ by
      simp [← hPQ l j])

private lemma sum_piFinset_add_single {d m : ℕ} (i : Fin d) (P Q : (Fin d → ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q] (hP : ∀ j, P j → multiAbs j ≤ m)
    (hPQ : ∀ j', j' i ≠ 0 → (P (j' - Pi.single i 1) ↔ Q j')) (G : (Fin d → ℕ) → ℝ) :
    ∑ j ∈ multiBox d m, (if P j then G (j + Pi.single i 1) else 0) =
    ∑ j' ∈ multiBox d (m + 1), if Q j' then (if j' i = 0 then 0 else G j') else 0 := by
  have hr : (∑ j' ∈ multiBox d (m + 1), if Q j' then (if j' i = 0 then 0 else G j') else 0) =
      ∑ j' ∈ multiBox d (m + 1), if Q j' ∧ j' i ≠ 0 then G j' else 0 :=
    Finset.sum_congr rfl fun j' _ ↦ by by_cases hj : j' i = 0 <;> simp [hj]
  rw [hr, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun j _ ↦ j + Pi.single i 1) (fun j' _ ↦ j' - Pi.single i 1)
    (fun j hj ↦ ?_) (fun j' hj' ↦ ?_) (fun j _ ↦ add_single_sub_single j i)
    (fun j' hj' ↦ sub_single_add_single (Finset.mem_filter.1 hj').2.2) (fun _ _ ↦ rfl)
  · rcases Finset.mem_filter.1 hj with ⟨_, hPj⟩; have hm := hP j hPj
    have hi : (j + Pi.single i 1 : Fin d → ℕ) i ≠ 0 := by simp
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k ↦ Finset.mem_range.2 ?_,
      (hPQ _ hi).1 (by simpa only [add_single_sub_single] using hPj), hi⟩
    by_cases hk : k = i
    · simp [hk]; have := le_multiAbs j i; omega
    · simp [hk]; have := le_multiAbs j k; omega
  · rcases Finset.mem_filter.1 hj' with ⟨_, hQj', hi⟩
    have hm := hP (j' - Pi.single i 1) ((hPQ j' hi).2 hQj')
    exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k ↦ Finset.mem_range.2
      (lt_of_le_of_lt (le_multiAbs _ k) (by omega)), (hPQ j' hi).2 hQj'⟩

/-- Multinomial formula expanding `D^k f(z)(h, ..., h)` in terms of `mixedPartial l j f z`. -/
theorem iteratedFDeriv_apply_const_eq_sum {d k : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ k f)
    (z h : ℝ × EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ k f z (fun _ ↦ h) =
      ∑ l ∈ Finset.range (k + 1),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (k + 1)),
          if l + multiAbs j = k then ((k ! : ℝ) / ((l ! : ℝ) * (multiFact j : ℝ))) *
            mixedPartial l j f z * h.1 ^ l * multiPow (fun i ↦ h.2 i) j else 0 := by
  induction k generalizing z with
  | zero => rw [iteratedFDeriv_zero_apply, sum_box_zero]; simp
  | succ k ih =>
    have hf_k : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    rw [(hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
      z).iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (fun w ↦ iteratedFDeriv ℝ k f w (fun _ ↦ h)) z h = _
    let c l j : ℝ := ((k ! : ℝ) / ((l ! : ℝ) * (multiFact j : ℝ))) * h.1 ^ l *
      multiPow (fun i ↦ h.2 i) j
    let T l' j' : ℝ := (((k + 1)! : ℝ) / ((l' ! : ℝ) * (multiFact j' : ℝ))) *
      mixedPartial l' j' f z * h.1 ^ l' * multiPow (fun i ↦ h.2 i) j'
    have hfun : (fun w ↦ iteratedFDeriv ℝ k f w (fun _ ↦ h)) = fun w ↦ ∑ l ∈ Finset.range (k + 1),
        ∑ j ∈ multiBox d k, if l + multiAbs j = k then c l j * mixedPartial l j f w else 0 :=
      funext fun w ↦ (ih hf_k w).trans (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl
        fun j _ ↦ by split_ifs <;> [dsimp [c]; skip] <;> ring)
    have hdiff l j (hlj : l + multiAbs j = k) : DifferentiableAt ℝ (mixedPartial l j f) z :=
      ((mixedPartial_contDiff l j hf (by exact_mod_cast (by omega : 1 + (l + multiAbs j) ≤ k + 1))
        ).differentiable one_ne_zero) z
    have hdt l j : DifferentiableAt ℝ (fun w ↦
        if l + multiAbs j = k then c l j * mixedPartial l j f w else 0) z := by
      split_ifs with hlj; exacts [(hdiff l j hlj).const_mul _, differentiableAt_const 0]
    rw [hfun, fderiv_fun_sum (fun l _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hdt l j), sum_apply]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hstep l : (fderiv ℝ (fun w ↦ ∑ j ∈ multiBox d k,
          if l + multiAbs j = k then c l j * mixedPartial l j f w else 0) z) h =
        (∑ j ∈ multiBox d k, if l + multiAbs j = k then
          (((l + 1 : ℕ) : ℝ) / (k + 1 : ℝ)) * T (l + 1) j else 0) +
        ∑ i : Fin d, ∑ j ∈ multiBox d k, if l + multiAbs j = k then
          (((j + Pi.single i 1 : Fin d → ℕ) i : ℝ) / (k + 1 : ℝ)) * T l (j + Pi.single i 1)
          else 0 := by
      rw [fderiv_fun_sum (fun j _ ↦ hdt l j), sum_apply]; conv_rhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hlj
      · rw [fderiv_const_mul (hdiff l j hlj), smul_apply, smul_eq_mul]
        have hdir : fderiv ℝ (mixedPartial l j f) z h = h.1 * mixedPartial (l + 1) j f z +
            ∑ i : Fin d, h.2 i * mixedPartial l (j + Pi.single i 1) f z := by
          conv_lhs => rw [prod_euclidean_decomp h]
          simp only [map_add, map_sum, map_smul, smul_eq_mul, mixedPartial_succ_fst]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [mixedPartial_succ_snd i hf
            (by exact_mod_cast (by omega : l + multiAbs j + 1 ≤ k + 1))])
        rw [hdir, show (((l + 1 : ℕ) : ℝ) / (k + 1 : ℝ)) * T (l + 1) j =
            c l j * (h.1 * mixedPartial (l + 1) j f z) by
          dsimp [T, c]; rw [Nat.factorial_succ k, Nat.factorial_succ l, pow_succ]; push_cast
          field_simp]
        simp_rw [show ∀ i : Fin d, (((j + Pi.single i 1 : Fin d → ℕ) i : ℝ) / (k + 1 : ℝ)) *
            T l (j + Pi.single i 1) = c l j * (h.2 i * mixedPartial l (j + Pi.single i 1) f z) by
          intro i; dsimp [T, c]; rw [Pi.single_eq_same, Nat.factorial_succ k, multiFact_add_single,
            multiPow_add_exp, multiPow_single]; push_cast; field_simp]
        rw [mul_add, Finset.mul_sum]
      · simp
    simp_rw [hstep, Finset.sum_add_distrib]
    have hA : (∑ l ∈ Finset.range (k + 1), ∑ j ∈ multiBox d k,
          if l + multiAbs j = k then (((l + 1 : ℕ) : ℝ) / (k + 1 : ℝ)) * T (l + 1) j else 0) =
        ∑ l' ∈ Finset.range (k + 2), ∑ j' ∈ multiBox d (k + 1),
          if l' + multiAbs j' = k + 1 then ((l' : ℝ) / (k + 1 : ℝ)) * T l' j' else 0 :=
      (sum_box_shift_fst (fun l j ↦ l + multiAbs j = k) (fun l' j' ↦ l' + multiAbs j' = k + 1)
        (fun _ _ h ↦ by omega) (fun _ _ ↦ by omega)
        fun l' j' ↦ ((l' : ℝ) / (k + 1 : ℝ)) * T l' j').trans
        (Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
          by_cases hl0 : l' = 0 <;> simp [hl0])
    have hB : (∑ l ∈ Finset.range (k + 1), ∑ i : Fin d, ∑ j ∈ multiBox d k,
          if l + multiAbs j = k then (((j + Pi.single i 1 : Fin d → ℕ) i : ℝ) / (k + 1 : ℝ)) *
            T l (j + Pi.single i 1) else 0) =
        ∑ l' ∈ Finset.range (k + 2), ∑ j' ∈ multiBox d (k + 1), ∑ i : Fin d,
          if l' + multiAbs j' = k + 1 then ((j' i : ℝ) / (k + 1 : ℝ)) * T l' j' else 0 := by
      symm; rw [Finset.sum_range_succ, add_comm, Finset.sum_eq_zero fun j' _ ↦
        Finset.sum_eq_zero fun i _ ↦ by split_ifs <;>
          [simp [Nat.eq_zero_of_le_zero ((le_multiAbs j' i).trans (by omega))]; rfl], zero_add]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun j' _ ↦ by
        by_cases hj0 : j' i = 0 <;> simp [hj0]).trans (sum_piFinset_add_single (m := k) i
        (fun j ↦ l + multiAbs j = k) (fun j' ↦ l + multiAbs j' = k + 1)
        (fun _ h ↦ by omega) (fun j' hj0 ↦ by
          conv_rhs => rw [← sub_single_add_single hj0, multiAbs_add, multiAbs_single]
          omega) fun j' ↦ ((j' i : ℝ) / (k + 1 : ℝ)) * T l j').symm
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l' _ ↦
      Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun j' _ ↦ ?_)
    by_cases hlj : l' + multiAbs j' = k + 1 <;> [simp only [hlj, ↓reduceIte]; simp [hlj]]
    have hnat : (l' : ℝ) + ∑ i : Fin d, (j' i : ℝ) = (k + 1 : ℝ) := by exact_mod_cast hlj
    rw [← Finset.sum_mul, ← add_mul, ← Finset.sum_div, ← add_div, hnat, div_self hk1, one_mul]

private lemma integral_one_sub_pow (m : ℕ) : ∫ t in (0 : ℝ)..1, (1 - t) ^ m = 1 / (m + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ m) 1, sub_self, sub_zero,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, one_div]

private lemma continuous_mixedPartial_seg {d n l : ℕ} {j : Fin d → ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (hlj : l + multiAbs j ≤ n) (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ ↦ mixedPartial l j f (u + t • (x - u))) :=
  (contDiff_zero.1 (mixedPartial_contDiff (m := 0) l j hf (by norm_cast; omega))).comp
    (continuous_const.add (continuous_id.smul continuous_const))

/-- Multivariate Taylor formula with integral remainder of order `n + 1` on
`ℝ × EuclideanSpace ℝ (Fin d)`. -/
theorem taylor_integral_eq {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (n + 1) f) (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    f x = taylorPoly d n f u x +
      ∑ l ∈ Finset.range (n + 2),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 2)),
          if l + multiAbs j = n + 1 then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) *
            ((n + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * mixedPartial l j f (u + t • (x - u))) *
            (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j else 0 := by
  have hmt := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := u) (y := x - u) (n := n)
    fun t _ ↦ hf.contDiffAt
  rw [add_sub_cancel] at hmt
  have hpoly : (∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f u (fun _ ↦ x - u)) =
      taylorPoly d n f u x := by
    rw [taylorPoly_eq_sum_taylorHomogTerm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [smul_eq_mul, iteratedFDeriv_apply_const_eq_sum (hf.of_le (by exact_mod_cast
      ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans (Nat.le_succ n)))),
      taylorHomogTerm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hkfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    split_ifs <;> [simp only [Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply]; skip] <;>
      [field_simp; ring]
  let R l j : ℝ := (((n + 1)! : ℝ) / ((l ! : ℝ) * (multiFact j : ℝ))) *
    (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j
  let g l j (t : ℝ) : ℝ := (1 - t) ^ n * mixedPartial l j f (u + t • (x - u))
  have hint_j l j : IntervalIntegrable
      (fun t : ℝ ↦ if l + multiAbs j = n + 1 then R l j * g l j t else 0) volume 0 1 := by
    split_ifs with hlj
    · exact (((continuous_const.sub continuous_id).pow n |>.mul
        (continuous_mixedPartial_seg hf hlj.le u x)).intervalIntegrable 0 1).const_mul _
    · exact IntervalIntegrable.zero
  have hpt (t : ℝ) : (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (u + t • (x - u)) (fun _ ↦ x - u) =
      ∑ l ∈ Finset.range (n + 2), ∑ j ∈ multiBox d (n + 1),
        if l + multiAbs j = n + 1 then R l j * g l j t else 0 := by
    rw [smul_eq_mul, iteratedFDeriv_apply_const_eq_sum hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    split_ifs <;> [dsimp [R, g]; skip] <;> ring
  rw [hmt, hpoly]; congr 1; simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ by
      convert IntervalIntegrable.sum (multiBox d (n + 1)) fun j _ ↦ hint_j l j using 1
      ext t; simp [Finset.sum_apply], smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_j l j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hlj
  · rw [intervalIntegral.integral_const_mul]; dsimp [R, g]; rw [Nat.factorial_succ n]
    have hnfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    push_cast; field_simp
  · simp

/-- Negated Taylor remainder identity for `taylorPoly d n f u x - f x` at order `n + 1`. -/
theorem taylorPoly_sub_self_eq {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (n + 1) f) (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    taylorPoly d n f u x - f x =
      -∑ l ∈ Finset.range (n + 2),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 2)),
          if l + multiAbs j = n + 1 then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) *
            ((n + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * mixedPartial l j f (u + t • (x - u))) *
            (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j else 0 := by
  linarith [taylor_integral_eq hf u x]

/-- Top-order integral representation of `taylorPoly d n f u x - f x` for `1 ≤ n`. -/
theorem taylor_integral_top_eq {d n : ℕ} (hn : 1 ≤ n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    taylorPoly d n f u x - f x =
      ∑ l ∈ Finset.range (n + 1),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
          if l + multiAbs j = n then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) *
            ((n : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) *
              (mixedPartial l j f u - mixedPartial l j f (u + t • (x - u)))) *
            (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
  rw [taylorPoly_succ, taylor_integral_eq hf u x,
    show ∀ A B C : ℝ, A + B - (A + C) = B - C from fun _ _ _ ↦ by ring,
    taylorHomogTerm_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hlj
  · have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ m * mixedPartial l j f u) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow m |>.mul continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ m * mixedPartial l j f (u + t • (x - u))) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow m |>.mul
        (continuous_mixedPartial_seg hf hlj.le u x)).intervalIntegrable 0 1
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hsub : mixedPartial l j f u - (m + 1 : ℝ) * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ m * mixedPartial l j f (u + t • (x - u)) = (m + 1 : ℝ) * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ m * (mixedPartial l j f u - mixedPartial l j f (u + t • (x - u))) := by
      rw [intervalIntegral.integral_congr (fun t _ ↦ mul_sub ((1 - t) ^ m) _ _),
        intervalIntegral.integral_sub hint1 hint2, mul_sub,
        intervalIntegral.integral_mul_const, integral_one_sub_pow]; field_simp
    simp only [Nat.succ_sub_one, Nat.cast_succ]; rw [← hsub]; ring
  · simp

private lemma abs_integral_remainder_sum_le {d m : ℕ} (u x : ℝ × EuclideanSpace ℝ (Fin d))
    {H : ℕ → (Fin d → ℕ) → ℝ → ℝ} {C : ℕ → (Fin d → ℕ) → ℝ}
    (hcont : ∀ l j, l + multiAbs j = m + 1 → Continuous (H l j))
    (hH : ∀ l j, l + multiAbs j = m + 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1, |H l j t| ≤ C l j) :
    |∑ l ∈ Finset.range (m + 2), ∑ j ∈ multiBox d (m + 1),
        if l + multiAbs j = m + 1 then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) *
          ((m + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ m * H l j t) *
          (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j else 0| ≤
      ∑ l ∈ Finset.range (m + 2), ∑ j ∈ multiBox d (m + 1),
        if l + multiAbs j = m + 1 then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) * C l j *
          |x.1 - u.1| ^ l * multiPow (fun i ↦ |x.2 i - u.2 i|) j else 0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  split_ifs with hlj
  · have hint1 : IntervalIntegrable (fun t : ℝ ↦ |(1 - t) ^ m * H l j t|) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow m |>.mul (hcont l j hlj)).abs.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ m * C l j) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow m |>.mul continuous_const).intervalIntegrable 0 1
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hb : |(m + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ m * H l j t| ≤ C l j := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
        zero_le_one).trans ((intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ by
          have h1t : 0 ≤ (1 - t) ^ m := pow_nonneg (sub_nonneg.2 ht.2) m
          rw [abs_mul, abs_of_nonneg h1t]
          exact mul_le_mul_of_nonneg_left (hH l j hlj t ht) h1t).trans_eq
            (by rw [intervalIntegral.integral_mul_const, integral_one_sub_pow])))
        (by positivity)).trans_eq (by field_simp)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ 1 / ((l ! : ℝ) * (multiFact j : ℝ))), abs_pow, abs_multiPow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
      (by positivity)) (by positivity)) (multiPow_nonneg (fun _ ↦ abs_nonneg _) j)
  · simp

/-- Pointwise remainder bound for `taylorPoly d n f u x - f x` when `f ∈ IsMixedCu d n`. -/
theorem abs_taylorPoly_sub_self_le {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCu d n f) (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    |taylorPoly d n f u x - f x| ≤
      ∑ l ∈ Finset.range (n + 1),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
          if l + multiAbs j = n then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) *
            (2 * supNorm (mixedPartial l j f)) * |x.1 - u.1| ^ l *
            multiPow (fun i ↦ |x.2 i - u.2 i|) j else 0 := by
  cases n with
  | zero =>
    rw [taylorPoly_zero, sum_box_zero]; have h0 := (hf.2 0 0 (by simp)).2
    simp only [mixedPartial_zero] at h0
    simpa [mixedPartial_zero] using (abs_sub _ _).trans
      ((add_le_add (abs_le_supNorm h0 u) (abs_le_supNorm h0 x)).trans_eq (by ring))
  | succ m =>
    rw [taylor_integral_top_eq (Nat.succ_pos m) hf.1 u x]
    simpa only [Nat.succ_sub_one, Nat.cast_succ] using abs_integral_remainder_sum_le (m := m) u x
      (H := fun l j t ↦ mixedPartial l j f u - mixedPartial l j f (u + t • (x - u)))
      (C := fun l j ↦ 2 * supNorm (mixedPartial l j f))
      (fun l j hlj ↦ continuous_const.sub (continuous_mixedPartial_seg hf.1 hlj.le u x))
      (fun l j hlj t _ ↦ (abs_sub _ _).trans ((add_le_add (abs_le_supNorm (hf.2 l j hlj).2 u)
        (abs_le_supNorm (hf.2 l j hlj).2 (u + t • (x - u)))).trans_eq (by ring)))

/-- Order-`(n + 1)` remainder bound for `taylorPoly d n f u x - f x` when
`f ∈ IsMixedCb d (n + 1)`. -/
theorem IsMixedCb.abs_taylorPoly_sub_self_le_succ {d n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d (n + 1) f)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    |taylorPoly d n f u x - f x| ≤
      ∑ l ∈ Finset.range (n + 2),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 2)),
          if l + multiAbs j = n + 1 then (1 / ((l ! : ℝ) * (multiFact j : ℝ))) *
            supNorm (arxiv_2506_02468.mixedPartial l j f) *
            |x.1 - u.1| ^ l * multiPow (fun i ↦ |x.2 i - u.2 i|) j else 0 := by
  rw [taylorPoly_sub_self_eq hf.1 u x, abs_neg]
  exact abs_integral_remainder_sum_le (m := n) u x
    (H := fun l j t ↦ arxiv_2506_02468.mixedPartial l j f (u + t • (x - u)))
    (C := fun l j ↦ supNorm (arxiv_2506_02468.mixedPartial l j f))
    (fun l j hlj ↦ continuous_mixedPartial_seg hf.1 hlj.le u x)
    (fun l j hlj t _ ↦ abs_le_supNorm (hf.2 l j hlj.le).2 (u + t • (x - u)))

end MultinomialAndIntegral

section DerivativeOfTaylor

/-- The Taylor polynomial `x ↦ taylorPoly d n f u x` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_taylorPoly (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ⊤ (fun x ↦ taylorPoly d n f u x) := by
  simp only [taylorPoly_def]
  refine ContDiff.sum fun l _ ↦ ContDiff.sum fun j _ ↦ ?_; split_ifs
  · simp_rw [mul_assoc]
    exact contDiff_const.mul (contDiff_const.mul
      ((((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).contDiff.sub contDiff_const).pow
        l).mul (contDiff_prod fun k _ ↦ (((EuclideanSpace.proj k).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))).contDiff.sub
            contDiff_const).pow (j k))))
  · exact contDiff_const

private lemma fderiv_eq_deriv_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ ⊤ F) (x v : E) :
    fderiv ℝ F x v = deriv (fun s : ℝ ↦ F (x + s • v)) 0 := by
  simpa using ((hF.differentiable (by simp) (x + (0 : ℝ) • v)).deriv_comp_add_smul
    (t := (0 : ℝ)) (y := v)).symm

private lemma deriv_box_sum_const_add_pow {d m : ℕ} (P : ℕ → (Fin d → ℕ) → Prop)
    [∀ l j, Decidable (P l j)] (A a : ℕ → (Fin d → ℕ) → ℝ) (e : ℕ → (Fin d → ℕ) → ℕ) :
    deriv (fun s : ℝ ↦ ∑ l ∈ Finset.range (m + 2), ∑ j ∈ multiBox d (m + 1),
        if P l j then A l j * (a l j + s) ^ e l j else 0) 0 =
      ∑ l ∈ Finset.range (m + 2), ∑ j ∈ multiBox d (m + 1),
        if P l j then A l j * (if e l j = 0 then 0 else (e l j : ℝ) * a l j ^ (e l j - 1))
        else 0 :=
  (HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.fun_sum fun j _ ↦ by
    by_cases hP : P l j
    · simp only [hP, ↓reduceIte]
      cases h : e l j with
      | zero => simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).const_mul (A l j)
      | succ k =>
        have ha : HasDerivAt (fun s : ℝ ↦ a l j + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (a l j)
        simpa [zero_add] using (ha.fun_pow (k + 1)).const_mul (A l j)
    · simpa [hP] using hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv

private lemma multiPow_add_smul_single {d : ℕ} (x u : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (j : Fin d → ℕ) (s : ℝ) :
    multiPow (fun k ↦ (x + s • EuclideanSpace.single i (1 : ℝ)) k - u k) j =
      (x i - u i + s) ^ j i * ∏ k ∈ Finset.univ.erase i, (x k - u k) ^ j k := by
  rw [multiPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  refine congrArg₂ (· * ·) (by simp [sub_add_eq_add_sub, add_sub_assoc])
    (Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk])

private lemma multiPow_sub_single {d : ℕ} (y : Fin d → ℝ) (i : Fin d) (j : Fin d → ℕ) :
    multiPow y (j - Pi.single i 1) = y i ^ (j i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ j k := by
  rw [multiPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Pi.sub_apply,
    Pi.single_eq_same]
  exact congrArg (y i ^ (j i - 1) * ·)
    (Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk])

/-- First-coordinate derivative of `taylorPoly d n f u` in `x`. -/
theorem fderiv_taylorPoly_fst {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ taylorPoly d n f u z) x ((1 : ℝ), 0) =
      if n = 0 then 0 else taylorPoly d (n - 1) (mixedPartial 1 0 f) u x := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
      fderiv_eq_deriv_add_smul (contDiff_taylorPoly d (m + 1) f u)]
    have hfun : (fun s : ℝ ↦ taylorPoly d (m + 1) f u (x + s • ((1 : ℝ), 0))) = fun s ↦
        ∑ l ∈ Finset.range (m + 2), ∑ j ∈ multiBox d (m + 1), if l + multiAbs j ≤ m + 1 then
          ((1 / ((l ! : ℝ) * (multiFact j : ℝ))) * mixedPartial l j f u *
            multiPow (fun i ↦ x.2 i - u.2 i) j) * (x.1 - u.1 + s) ^ l else 0 := by
      ext s; simp only [taylorPoly_def]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> [simp [add_sub_assoc]; rfl]; ring
    rw [hfun, deriv_box_sum_const_add_pow, Finset.sum_range_succ', Finset.sum_eq_zero (fun j _ ↦
      by split_ifs <;> simp : ∀ j ∈ multiBox d (m + 1), _ = (0 : ℝ)), add_zero, taylorPoly_def]
    refine Finset.sum_congr rfl fun l' _ ↦ (sum_piFinset_mono (Nat.le_succ m)
      (fun j h ↦ by omega) _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      show l' + 1 + multiAbs j ≤ m + 1 ↔ l' + multiAbs j ≤ m by omega]
    split_ifs with h1
    · rw [show mixedPartial (l' + 1) j f = mixedPartial l' j (mixedPartial 1 0 f) from by
        simpa using mixedPartial_add (l₁ := l') (l₂ := 1) (j₁ := j) (j₂ := 0) hf
          (by rw [add_zero]; exact_mod_cast (by omega : l' + 1 + multiAbs j ≤ m + 1)),
        Nat.factorial_succ l']
      have hne : (l' ! : ℝ) ≠ 0 ∧ (multiFact j : ℝ) ≠ 0 :=
        ⟨Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l'), Nat.cast_ne_zero.2 (multiFact_ne_zero j)⟩
      push_cast; field_simp
    · rfl

/-- Spatial coordinate derivative of `taylorPoly d n f u` in `x` along `(0, e_i)`. -/
theorem fderiv_taylorPoly_snd {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (i : Fin d) (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ taylorPoly d n f u z) x (0, EuclideanSpace.single i 1) =
      if n = 0 then 0 else taylorPoly d (n - 1) (mixedPartial 0 (Pi.single i 1) f) u x := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
      fderiv_eq_deriv_add_smul (contDiff_taylorPoly d (m + 1) f u)]
    have hfun : (fun s : ℝ ↦ taylorPoly d (m + 1) f u
        (x + s • ((0 : ℝ), EuclideanSpace.single i 1))) = fun s ↦
        ∑ l ∈ Finset.range (m + 2), ∑ j ∈ multiBox d (m + 1), if l + multiAbs j ≤ m + 1 then
          ((1 / ((l ! : ℝ) * (multiFact j : ℝ))) * mixedPartial l j f u * (x.1 - u.1) ^ l *
            ∏ k ∈ Finset.univ.erase i, (x.2 k - u.2 k) ^ j k) * (x.2 i - u.2 i + s) ^ j i
        else 0 := by
      ext s; simp only [taylorPoly_def]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs
      · rw [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.snd_add, Prod.smul_snd,
          multiPow_add_smul_single]; ring
      · rfl
    rw [hfun, deriv_box_sum_const_add_pow, Finset.sum_range_succ, Finset.sum_eq_zero (fun j _ ↦ by
      split_ifs with hle hj0 <;> [simp; exact absurd (le_multiAbs j i) (by omega); rfl] :
        ∀ j ∈ multiBox d (m + 1), _ = (0 : ℝ)), add_zero, taylorPoly_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; symm
    refine (Finset.sum_congr rfl fun j _ ↦ by simp only [add_single_sub_single]).trans
      ((sum_piFinset_add_single i (fun j ↦ l + multiAbs j ≤ m) (fun j' ↦ l + multiAbs j' ≤ m + 1)
        (fun _ h ↦ by omega) (fun j' hj0 ↦ by
          conv_rhs => rw [← sub_single_add_single hj0, multiAbs_add, multiAbs_single]
          omega) fun j' ↦ (1 / ((l ! : ℝ) * (multiFact (j' - Pi.single i 1) : ℝ))) *
          mixedPartial l (j' - Pi.single i 1) (mixedPartial 0 (Pi.single i 1) f) u *
          (x.1 - u.1) ^ l * multiPow (fun k ↦ x.2 k - u.2 k) (j' - Pi.single i 1)).trans
        (Finset.sum_congr rfl fun j _ ↦ ?_))
    by_cases hj0 : j i = 0 <;> [simp [hj0]; simp only [hj0, ↓reduceIte]]
    split_ifs with hle
    · have hj' : (j - Pi.single i 1) + Pi.single i 1 = j := sub_single_add_single hj0
      have hmp : mixedPartial l (j - Pi.single i 1) (mixedPartial 0 (Pi.single i 1) f) =
          mixedPartial l j f := by
        have h := (mixedPartial_add (l₁ := l) (l₂ := 0) (j₁ := j - Pi.single i 1)
          (j₂ := Pi.single i 1) hf (by exact_mod_cast (by rw [add_zero, hj']; exact hle))).symm
        rwa [add_zero, hj'] at h
      have hne : (j i : ℝ) ≠ 0 ∧ (multiFact (j - Pi.single i 1) : ℝ) ≠ 0 ∧ (l ! : ℝ) ≠ 0 :=
        ⟨Nat.cast_ne_zero.2 hj0, Nat.cast_ne_zero.2 (multiFact_ne_zero _),
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l)⟩
      rw [hmp, multiFact_sub_single hj0, multiPow_sub_single]; push_cast; field_simp
    · rfl

private lemma mixedPartial_taylorPoly_aux {d : ℕ} (k : ℕ) :
    ∀ {n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ n f →
      ∀ {a : ℕ} {b : Fin d → ℕ}, a + multiAbs b = k → a + multiAbs b ≤ n →
      ∀ u x, mixedPartial a b (fun z ↦ taylorPoly d n f u z) x =
        taylorPoly d (n - k) (mixedPartial a b f) u x := by
  induction k with
  | zero =>
    intro n f _ a b hk _ u x; obtain ⟨rfl, hb⟩ : a = 0 ∧ multiAbs b = 0 := ⟨by omega, by omega⟩
    obtain rfl := multiAbs_eq_zero_iff.1 hb; simp
  | succ k ih =>
    intro n f hf a b hk hkn u x; cases a with
    | succ a' =>
      have hstep : mixedPartial (a' + 1) b (fun z ↦ taylorPoly d n f u z) =
          mixedPartial 1 0 (mixedPartial a' b (fun z ↦ taylorPoly d n f u z)) := by
        simpa [Nat.add_comm] using mixedPartial_add (l₁ := 1) (l₂ := a') (j₁ := 0) (j₂ := b)
          (contDiff_taylorPoly d n f u) (by simp)
      have hmp : mixedPartial 1 0 (mixedPartial a' b f) = mixedPartial (a' + 1) b f := by
        simpa [Nat.add_comm] using (mixedPartial_add (l₁ := 1) (l₂ := a') (j₁ := 0) (j₂ := b)
          hf (by norm_cast; simp; omega)).symm
      rw [hstep, show mixedPartial a' b (fun z ↦ taylorPoly d n f u z) =
          fun z ↦ taylorPoly d (n - k) (mixedPartial a' b f) u z from
        funext fun z ↦ ih hf (by omega) (by omega) u z,
        mixedPartial_succ_fst 0 0, mixedPartial_zero, fderiv_taylorPoly_fst
        (mixedPartial_contDiff (m := ((n - k : ℕ) : WithTop ℕ∞)) a' b hf (by norm_cast; omega)),
        ite_eq_right (by omega : n - k ≠ 0), hmp, Nat.sub_sub]
    | zero =>
      obtain ⟨i, hi⟩ : ∃ i : Fin d, b i ≠ 0 := by
        by_contra h; push Not at h; have := multiAbs_eq_zero_iff.2 (funext h); omega
      let b' : Fin d → ℕ := b - Pi.single i 1
      have hbb' : b' + Pi.single i 1 = b := sub_single_add_single hi
      have hb'abs : multiAbs b' + 1 = multiAbs b := by
        conv_rhs => rw [← hbb', multiAbs_add, multiAbs_single]
      have hmp : mixedPartial 0 (Pi.single i 1) (mixedPartial 0 b' f) = mixedPartial 0 b f := by
        simpa [add_comm (Pi.single i 1) b', hbb'] using (mixedPartial_add (l₁ := 0) (l₂ := 0)
          (j₁ := Pi.single i 1) (j₂ := b') hf (by
            rw [add_comm (Pi.single i 1) b', hbb']
            exact_mod_cast (by omega : 0 + 0 + multiAbs b ≤ n))).symm
      conv_lhs => rw [← hbb']
      rw [mixedPartial_succ_snd i (contDiff_taylorPoly d n f u) (by simp),
        show mixedPartial 0 b' (fun z ↦ taylorPoly d n f u z) =
          fun z ↦ taylorPoly d (n - k) (mixedPartial 0 b' f) u z from
        funext fun z ↦ ih hf (by omega) (by omega) u z,
        fderiv_taylorPoly_snd (mixedPartial_contDiff (m := ((n - k : ℕ) : WithTop ℕ∞)) 0 b' hf
          (by norm_cast; omega)) i, ite_eq_right (by omega : n - k ≠ 0), hmp, Nat.sub_sub]

/-- Mixed partial derivatives of order `a + |b| ≤ n` of the Taylor polynomial `taylorPoly d n f u`
equal the Taylor polynomial of order `n - (a + |b|)` of `mixedPartial a b f`. -/
theorem mixedPartial_taylorPoly {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (u : ℝ × EuclideanSpace ℝ (Fin d))
    {a : ℕ} {b : Fin d → ℕ} (hab : a + multiAbs b ≤ n)
    (x : ℝ × EuclideanSpace ℝ (Fin d)) :
    mixedPartial a b (fun z ↦ taylorPoly d n f u z) x =
      taylorPoly d (n - (a + multiAbs b)) (mixedPartial a b f) u x :=
  mixedPartial_taylorPoly_aux (a + multiAbs b) hf rfl hab u x

end DerivativeOfTaylor

end Papers.arxiv_2506_02468
