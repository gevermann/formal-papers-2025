module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hulse, "Unique Bernoulli Gibbs states
   and g -measures", arXiv:2504.15750, https://arxiv.org/abs/2504.15750, DOI:
   https://doi.org/10.1017/etds.2026.10330. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15750.InteractionPotential
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Ratio Bounds for Specification Sequences

Transfer operators $L_{m,n}$ (`transferOp`), local/global ratio functions (`rhoAt`, `rho`) and
their bridge to $\pi_{[0,n]}^{\mathcal{V}}$ (`rhoAt_mul_le_piSet_div`), Lemma 3.2 (`lem_rb1_at`,
`lem_rb1`), recursion `rbRec`, partial sums `rbPartialSum`, Lemma 3.3 (`lem_rb2`), repaired
Proposition 3.1 (`rbRec_le_sqrt_rhoAt_mul`, `prop_rb_repaired`, `prop_rb_repaired_zero`), and the
counterexample on $\mathrm{Bool}^{\mathbb{Z}}$ (`counterexampleSeq`,
`line893_and_prop_rb_counterexample`) refuting line 893 and literal Proposition 3.1
(`main.tex`, Section 3 lines 635–906 and Section 4 lines 1035–1037).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology

/-! ### Transfer operators and ratio functions -/

section TransferOperators
variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Transfer operator $L_{m,n} h(x) = \sum_{y \in [x]_{[m,n]^c}} (\prod_{i=m}^n f_i(y)) h(y)$. -/
noncomputable def transferOp (seq : SpecSeq ℤ S) (m n : ℕ) (h : (ℤ → S) → ℝ) (x : ℤ → S) : ℝ :=
  sumOutside (Finset.Icc (m : ℤ) (n : ℤ)) x (fun y ↦ (∏ i ∈ Finset.Icc m n, seq.f i y) * h y)
/-- Unapplied definitional unfolding of `transferOp`. -/
theorem transferOp_def (seq : SpecSeq ℤ S) (m n : ℕ) (h : (ℤ → S) → ℝ) :
    transferOp seq m n h = fun x ↦ sumOutside (Finset.Icc (m : ℤ) (n : ℤ)) x
      (fun y ↦ (∏ i ∈ Finset.Icc m n, seq.f i y) * h y) := by rfl
/-- Pointwise evaluation of `transferOp`. -/
theorem transferOp_apply (seq : SpecSeq ℤ S) (m n : ℕ) (h : (ℤ → S) → ℝ) (x : ℤ → S) :
    transferOp seq m n h x = sumOutside (Finset.Icc (m : ℤ) (n : ℤ)) x
      (fun y ↦ (∏ i ∈ Finset.Icc m n, seq.f i y) * h y) := by rfl
/-- Nonnegativity of `transferOp seq m n h x` for nonnegative `h`. -/
theorem transferOp_nonneg (seq : SpecSeq ℤ S) (m n : ℕ) {h : (ℤ → S) → ℝ}
    (hh : ∀ y, 0 ≤ h y) (x : ℤ → S) : 0 ≤ transferOp seq m n h x :=
  sumOutside_nonneg _ x fun y ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ seq.nonneg i y) (hh y)
/-- Additivity of `transferOp` in the integrand. -/
theorem transferOp_add (seq : SpecSeq ℤ S) (m n : ℕ) (h₁ h₂ : (ℤ → S) → ℝ) (x : ℤ → S) :
    transferOp seq m n (fun y ↦ h₁ y + h₂ y) x =
      transferOp seq m n h₁ x + transferOp seq m n h₂ x := by
  simp only [transferOp_apply, mul_add, sumOutside_add]
/-- Subtraction linearity of `transferOp` in the integrand. -/
theorem transferOp_sub (seq : SpecSeq ℤ S) (m n : ℕ) (h₁ h₂ : (ℤ → S) → ℝ) (x : ℤ → S) :
    transferOp seq m n (fun y ↦ h₁ y - h₂ y) x =
      transferOp seq m n h₁ x - transferOp seq m n h₂ x := by
  linarith [show transferOp seq m n (fun y ↦ h₁ y - h₂ y) x + transferOp seq m n h₂ x =
    transferOp seq m n h₁ x by rw [← transferOp_add]; simp]
/-- Scalar homogeneity of `transferOp`. -/
theorem transferOp_mul_left (seq : SpecSeq ℤ S) (m n : ℕ) (c : ℝ) (h : (ℤ → S) → ℝ) (x : ℤ → S) :
    transferOp seq m n (fun y ↦ c * h y) x = c * transferOp seq m n h x := by
  rw [transferOp_apply, transferOp_apply, ← sumOutside_mul_left]; congr 1; ext y; ring
/-- Finite-sum linearity of `transferOp`. -/
theorem transferOp_sum {ι : Type*} (seq : SpecSeq ℤ S) (m n : ℕ) (s : Finset ι)
    (h : ι → (ℤ → S) → ℝ) (x : ℤ → S) :
    transferOp seq m n (fun y ↦ ∑ j ∈ s, h j y) x = ∑ j ∈ s, transferOp seq m n (h j) x := by
  classical induction s using Finset.induction_on with
  | empty => simp [transferOp_apply, sumOutside_const]
  | @insert a t ha ih => simp only [Finset.sum_insert ha, transferOp_add, ih]
/-- Congruence of `transferOp` for integrands agreeing on `[x]_{[m,n]^c}`. -/
theorem transferOp_congr_of_agreeOn (seq : SpecSeq ℤ S) (m n : ℕ) {h₁ h₂ : (ℤ → S) → ℝ}
    {x : ℤ → S} (hh : ∀ y, agreeOn ((Finset.Icc (m : ℤ) (n : ℤ) : Set ℤ)ᶜ) y x → h₁ y = h₂ y) :
    transferOp seq m n h₁ x = transferOp seq m n h₂ x := by
  simp only [transferOp_apply, sumOutside_eq_sum_patch]
  exact Finset.sum_congr rfl fun ζ _ ↦ by rw [hh _ (agreeOn_patch_compl _ x ζ)]
/-- Monotonicity of `transferOp` for integrands ordered on `[x]_{[m,n]^c}`. -/
theorem transferOp_mono_of_agreeOn (seq : SpecSeq ℤ S) (m n : ℕ) {h₁ h₂ : (ℤ → S) → ℝ}
    {x : ℤ → S} (hh : ∀ y, agreeOn ((Finset.Icc (m : ℤ) (n : ℤ) : Set ℤ)ᶜ) y x → h₁ y ≤ h₂ y) :
    transferOp seq m n h₁ x ≤ transferOp seq m n h₂ x := by
  simp only [transferOp_apply, sumOutside_eq_sum_patch]
  exact Finset.sum_le_sum fun ζ _ ↦ mul_le_mul_of_nonneg_left
    (hh _ (agreeOn_patch_compl _ x ζ)) (Finset.prod_nonneg fun i _ ↦ seq.nonneg i _)
/-- Strict positivity of `transferOp seq m n (fun _ ↦ 1) x`. -/
theorem transferOp_pos_one [Nonempty S] (seq : SpecSeq ℤ S) (m n : ℕ) (x : ℤ → S) :
    0 < transferOp seq m n (fun _ ↦ 1) x :=
  sumOutside_pos _ x fun y ↦ by simpa using Finset.prod_pos fun i _ ↦ seq.pos i y
/-- Strict positivity of `transferOp` on any cylinder supported inside `[m, n]`. -/
theorem transferOp_pos_cylinder (seq : SpecSeq ℤ S) (m n : ℕ) {Λ : Finset ℤ}
    (hΛ : Λ ⊆ Finset.Icc (m : ℤ) (n : ℤ)) (z x : ℤ → S) :
    0 < transferOp seq m n ((cylinder Λ z).indicator 1) x := by
  rw [transferOp_apply, sumOutside_eq_sum_patch]; let I := Finset.Icc (m : ℤ) (n : ℤ)
  have hm : patch I x (I.restrict z) ∈ cylinder Λ z := fun i hi ↦ by rw [patch_of_mem (hΛ hi)]; rfl
  refine lt_of_lt_of_le (by
      rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
      exact Finset.prod_pos fun i _ ↦ seq.pos i _)
    (Finset.single_le_sum (f := fun ξ : I → S ↦ (∏ i ∈ Finset.Icc m n, seq.f i (patch I x ξ)) *
        (cylinder Λ z).indicator 1 (patch I x ξ)) (fun _ _ ↦ mul_nonneg (Finset.prod_nonneg
        fun i _ ↦ seq.nonneg i _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (Finset.mem_univ (I.restrict z)))
omit [MeasurableSpace S] in
private lemma cylinder_indicator_partition {I : Type*} [DecidableEq I] {Λ₁ Λ₂ : Finset I}
    (hsub : Λ₁ ⊆ Λ₂) (z w : I → S) :
    (cylinder Λ₁ z).indicator (1 : (I → S) → ℝ) w =
      ∑ η : (Λ₂ \ Λ₁ : Finset I) → S, (cylinder Λ₂ (patch (Λ₂ \ Λ₁) z η)).indicator 1 w := by
  by_cases hw : w ∈ cylinder Λ₁ z
  · rw [Set.indicator_of_mem hw, Pi.one_apply, Finset.sum_eq_single ((Λ₂ \ Λ₁).restrict w)]
    · rw [Set.indicator_of_mem (fun i hi ↦ (em (i ∈ Λ₁)).elim
        (fun h ↦ by rw [patch_of_notMem (by simp [h])]; exact hw i h)
        (fun h ↦ by rw [patch_of_mem (Finset.mem_sdiff.mpr ⟨hi, h⟩)]; rfl)), Pi.one_apply]
    · exact fun _ _ hη ↦ Set.indicator_of_notMem (fun hm ↦ hη (funext fun i ↦ by
        simpa [patch_of_mem i.2, Finset.restrict_def] using
          (hm i.1 (Finset.mem_sdiff.mp i.2).1).symm)) 1
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Set.indicator_of_notMem hw, Finset.sum_eq_zero]
    exact fun _ _ ↦ Set.indicator_of_notMem (fun hm ↦ hw fun i hi ↦ by
      simpa [patch_of_notMem (show i ∉ Λ₂ \ Λ₁ by simp [hi])] using hm i (hsub hi)) 1
/-- Single-step decomposition of `transferOp seq m (m + n)` into coordinate `m` and `[m+1, m+n]`. -/
theorem transferOp_step (seq : SpecSeq ℤ S) (m n : ℕ) (h : (ℤ → S) → ℝ) (x : ℤ → S) :
    transferOp seq m (m + n) h x = ∑ s : S,
      transferOp seq (m + 1) (m + n) (fun y ↦ seq.f m y * h y) (updateCoord x (m : ℤ) s) := by
  rw [transferOp_apply, sumOutside_subset_eq (Finset.Icc_subset_Icc (by omega) le_rfl :
      Finset.Icc ((m + 1 : ℕ) : ℤ) ((m + n : ℕ) : ℤ) ⊆ _),
    show Finset.Icc (m : ℤ) ((m + n : ℕ) : ℤ) \ Finset.Icc ((m + 1 : ℕ) : ℤ) ((m + n : ℕ) : ℤ) =
      {(m : ℤ)} by ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega,
    sumOutside_singleton]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [transferOp_apply]; congr 1; ext y
  rw [show Finset.Icc m (m + n) = insert m (Finset.Icc (m + 1) (m + n)) by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]; ring
/-- Cylinder-restricted single-step decomposition of `transferOp seq m (m + n)`. -/
theorem transferOp_step_cylinder (seq : SpecSeq ℤ S) (m n : ℕ) {Λ : Finset ℤ}
    (hm : (m : ℤ) ∈ Λ) (z x : ℤ → S) :
    transferOp seq m (m + n) ((cylinder Λ z).indicator 1) x =
      transferOp seq (m + 1) (m + n)
        (fun y ↦ seq.f m y * (cylinder Λ z).indicator 1 y) (updateCoord x (m : ℤ) (z (m : ℤ))) := by
  rw [transferOp_step, Finset.sum_eq_single (z (m : ℤ))]
  · intro s _ hs
    rw [show (0 : ℝ) = transferOp seq (m + 1) (m + n) (fun _ ↦ 0) (updateCoord x (m : ℤ) s) by
      simp [transferOp_apply, sumOutside_const]]
    refine transferOp_congr_of_agreeOn seq (m + 1) (m + n) fun y hy ↦ ?_
    have hym : y (m : ℤ) = s := by simpa using agreeOn_iff.mp hy (m : ℤ) (by simp)
    rw [Set.indicator_of_notMem (fun (hmem : y ∈ cylinder Λ z) ↦ hs (hym.symm.trans (hmem _ hm))),
      mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
/-- Invariance of `transferOp seq (m + 1) (m + n)` under updating coordinate `m`. -/
theorem transferOp_updateCoord_eq (seq : SpecSeq ℤ S)
    (hΛ : ∀ j, seq.Λ j = Finset.Icc (0 : ℤ) (j : ℤ)) (m n : ℕ) {h : (ℤ → S) → ℝ}
    (hh : ∀ u v : ℤ → S, agreeOn ({(m : ℤ)}ᶜ) u v → h u = h v) (x : ℤ → S) (s : S) :
    transferOp seq (m + 1) (m + n) h (updateCoord x (m : ℤ) s) =
      transferOp seq (m + 1) (m + n) h x := by
  simp only [transferOp_apply, sumOutside_eq_sum_patch]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  let Δ := Finset.Icc ((m + 1 : ℕ) : ℤ) ((m + n : ℕ) : ℤ)
  have hag : agreeOn ({(m : ℤ)}ᶜ) (patch Δ (updateCoord x (m : ℤ) s) ξ) (patch Δ x ξ) :=
    agreeOn_iff.mpr fun j hj ↦ (em (j ∈ Δ)).elim (fun h ↦ by simp [patch_of_mem h])
      fun h ↦ by simp [patch_of_notMem h, updateCoord_of_ne (by simpa using hj)]
  rw [hh _ _ hag]; congr 1
  exact Finset.prod_congr rfl fun i hi ↦ seq.f_eq_of_agreeOn_compl (m := m)
    (by have := (Finset.mem_Icc.mp hi).1; omega)
    (agreeOn_mono (show ((seq.Λ m : Set ℤ)ᶜ) ⊆ ({(m : ℤ)}ᶜ) from fun j hj hjm ↦ by
      rw [Set.mem_compl_iff, Finset.mem_coe, hΛ m, Set.mem_singleton_iff.mp hjm] at hj
      exact hj (by simp)) hag)

/-- Local ratio function $\rho_{m,k}^{(n)}(x, y)$ at starting index $m$. -/
noncomputable def rhoAt (seq : SpecSeq ℤ S) (m n : ℕ) (k : ℤ) (x y : ℤ → S) : ℝ :=
  if 0 ≤ k then
    let Λ := Finset.Icc (m : ℤ) ((m + k.toNat : ℕ) : ℤ)
    sInf (Set.range fun ζ : Λ → S ↦
      transferOp seq m (m + n) ((cylinder Λ (patch Λ x ζ)).indicator 1) x /
      transferOp seq m (m + n) ((cylinder Λ (patch Λ x ζ)).indicator 1) y)
  else transferOp seq m (m + n) (fun _ ↦ 1) x / transferOp seq m (m + n) (fun _ ↦ 1) y
/-- Definitional unfolding of `rhoAt`. -/
theorem rhoAt_def (seq : SpecSeq ℤ S) (m n : ℕ) (k : ℤ) (x y : ℤ → S) :
    rhoAt seq m n k x y = if 0 ≤ k then
      let Λ := Finset.Icc (m : ℤ) ((m + k.toNat : ℕ) : ℤ)
      sInf (Set.range fun ζ : Λ → S ↦
        transferOp seq m (m + n) ((cylinder Λ (patch Λ x ζ)).indicator 1) x /
        transferOp seq m (m + n) ((cylinder Λ (patch Λ x ζ)).indicator 1) y)
    else transferOp seq m (m + n) (fun _ ↦ 1) x / transferOp seq m (m + n) (fun _ ↦ 1) y := by rfl
/-- Evaluation of `rhoAt` for negative `k` (in particular `k = -1`). -/
theorem rhoAt_of_neg (seq : SpecSeq ℤ S) (m n : ℕ) {k : ℤ} (hk : k < 0) (x y : ℤ → S) :
    rhoAt seq m n k x y =
      transferOp seq m (m + n) (fun _ ↦ 1) x / transferOp seq m (m + n) (fun _ ↦ 1) y := by
  rw [rhoAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)]
/-- Evaluation of `rhoAt` at a natural number index `k : ℕ`. -/
theorem rhoAt_of_nat (seq : SpecSeq ℤ S) (m n k : ℕ) (x y : ℤ → S) :
    let Λ := Finset.Icc (m : ℤ) ((m + k : ℕ) : ℤ)
    rhoAt seq m n (k : ℤ) x y = sInf (Set.range fun ζ : Λ → S ↦
      transferOp seq m (m + n) ((cylinder Λ (patch Λ x ζ)).indicator 1) x /
      transferOp seq m (m + n) ((cylinder Λ (patch Λ x ζ)).indicator 1) y) := by
  rw [rhoAt_def, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg k) h]
  simp only [Int.toNat_natCast]
/-- Exact reciprocal identity $\rho_{m,-1}^{(n)}(x,y)\rho_{m,-1}^{(n)}(y,x) = 1$. -/
theorem rhoAt_neg_one_mul_symm [Nonempty S] (seq : SpecSeq ℤ S) (m n : ℕ) (x y : ℤ → S) :
    rhoAt seq m n (-1) x y * rhoAt seq m n (-1) y x = 1 := by
  rw [rhoAt_of_neg seq m n (by norm_num), rhoAt_of_neg seq m n (by norm_num)]
  field_simp [(transferOp_pos_one seq m (m + n) x).ne', (transferOp_pos_one seq m (m + n) y).ne']
/-- Nonnegativity of `rhoAt`. -/
theorem rhoAt_nonneg (seq : SpecSeq ℤ S) (m n : ℕ) (k : ℤ) (x y : ℤ → S) :
    0 ≤ rhoAt seq m n k x y := by
  rw [rhoAt_def]; split_ifs
  · exact Real.sInf_nonneg fun _ ⟨_, hζ⟩ ↦ hζ ▸ div_nonneg
      (transferOp_nonneg _ _ _ (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) _)
      (transferOp_nonneg _ _ _ (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) _)
  · exact div_nonneg (transferOp_nonneg _ _ _ (fun _ ↦ zero_le_one) _)
      (transferOp_nonneg _ _ _ (fun _ ↦ zero_le_one) _)
/-- Upper-bound property of `rhoAt` against any configuration cylinder ratio. -/
theorem rhoAt_le_ratio_cylinder (seq : SpecSeq ℤ S) (m n k : ℕ) (x y z : ℤ → S) :
    let Λ := Finset.Icc (m : ℤ) ((m + k : ℕ) : ℤ)
    rhoAt seq m n (k : ℤ) x y ≤
      transferOp seq m (m + n) ((cylinder Λ z).indicator 1) x /
      transferOp seq m (m + n) ((cylinder Λ z).indicator 1) y := by
  intro Λ; rw [rhoAt_of_nat]
  have hcyl : cylinder Λ (patch Λ x (Λ.restrict z)) = cylinder Λ z := by
    ext w; simp only [SymbolicDynamics.FullShift.mem_cylinder]
    exact forall₂_congr fun i hi ↦ by simp [patch_of_mem hi, Finset.restrict_def]
  exact csInf_le ⟨0, fun _ ⟨_, hξ⟩ ↦ hξ ▸ div_nonneg
    (transferOp_nonneg _ _ _ (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) _)
    (transferOp_nonneg _ _ _ (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) _)⟩
    ⟨Λ.restrict z, by dsimp only; rw [hcyl]⟩
/-- Strict positivity of `rhoAt seq m n k x y` whenever `k ≤ n`. -/
theorem rhoAt_pos [Nonempty S] (seq : SpecSeq ℤ S) (m n : ℕ) {k : ℤ} (hk : k ≤ n) (x y : ℤ → S) :
    0 < rhoAt seq m n k x y := by
  by_cases hkn : 0 ≤ k
  · lift k to ℕ using hkn; have hk' : k ≤ n := by exact_mod_cast hk
    let Λ := Finset.Icc (m : ℤ) ((m + k : ℕ) : ℤ); rw [rhoAt_of_nat]
    let g : (Λ → S) → ℝ := fun ζ ↦
      transferOp seq m (m + n) ((cylinder Λ (patch Λ x ζ)).indicator 1) x /
      transferOp seq m (m + n) ((cylinder Λ (patch Λ x ζ)).indicator 1) y
    obtain ⟨ζ₀, -, hmin⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    have hsub : Λ ⊆ Finset.Icc (m : ℤ) ((m + n : ℕ) : ℤ) := Finset.Icc_subset_Icc le_rfl (by omega)
    exact lt_of_lt_of_le (div_pos (transferOp_pos_cylinder seq m (m + n) hsub _ x)
        (transferOp_pos_cylinder seq m (m + n) hsub _ y))
      (le_csInf ⟨g ζ₀, ζ₀, rfl⟩ (by rintro _ ⟨ζ, rfl⟩; exact hmin ζ (Finset.mem_univ _)))
  · rw [rhoAt_of_neg seq m n (not_le.mp hkn)]
    exact div_pos (transferOp_pos_one seq m (m + n) x) (transferOp_pos_one seq m (m + n) y)
/-- Monotonicity $\rho_{m,0}^{(n)}(x,y) \le \rho_{m,-1}^{(n)}(x,y)$. -/
theorem rhoAt_zero_le_neg_one [Nonempty S] (seq : SpecSeq ℤ S) (m n : ℕ) (x y : ℤ → S) :
    rhoAt seq m n 0 x y ≤ rhoAt seq m n (-1) x y := by
  rw [rhoAt_of_neg seq m n (k := -1) (by norm_num),
    le_div_iff₀ (transferOp_pos_one seq m (m + n) y)]
  let Λ₀ := Finset.Icc (m : ℤ) ((m + 0 : ℕ) : ℤ)
  have hcyl0 : cylinder (∅ : Finset ℤ) x = Set.univ := by
    ext w; simp [SymbolicDynamics.FullShift.mem_cylinder]
  rw [show (fun _ : ℤ → S ↦ (1 : ℝ)) = fun w ↦ ∑ η : (Λ₀ \ ∅ : Finset ℤ) → S,
      (cylinder Λ₀ (patch (Λ₀ \ ∅) x η)).indicator 1 w by
    ext w; simpa [hcyl0] using cylinder_indicator_partition (Finset.empty_subset Λ₀) x w,
    transferOp_sum, transferOp_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun η _ ↦ (le_div_iff₀ (transferOp_pos_cylinder seq m (m + n)
    (Finset.Icc_subset_Icc le_rfl (by omega) : Λ₀ ⊆ _) _ y)).mp
    (by simpa only [Nat.cast_zero] using rhoAt_le_ratio_cylinder seq m n 0 x y _)
/-- Antitonicity $\rho_{m,k+1}^{(n)}(x,y) \le \rho_{m,k}^{(n)}(x,y)$ for $-1 \le k$, $k+1 \le n$. -/
theorem rhoAt_mono_k [Nonempty S] (seq : SpecSeq ℤ S) (m n : ℕ) {k : ℤ}
    (hk0 : -1 ≤ k) (hkn : k + 1 ≤ n) (x y : ℤ → S) :
    rhoAt seq m n (k + 1) x y ≤ rhoAt seq m n k x y := by
  by_cases hneg : k < 0
  · obtain rfl : k = -1 := by omega
    simpa using rhoAt_zero_le_neg_one seq m n x y
  · lift k to ℕ using (not_lt.mp hneg); have hkn' : k + 1 ≤ n := by exact_mod_cast hkn
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, rhoAt_of_nat seq m n k x y]
    refine le_csInf ⟨_, fun _ ↦ Classical.arbitrary S, rfl⟩ ?_; rintro _ ⟨ζ, rfl⟩
    let Λ₀ := Finset.Icc (m : ℤ) ((m + k : ℕ) : ℤ)
    let Λ₁ := Finset.Icc (m : ℤ) ((m + (k + 1) : ℕ) : ℤ)
    rw [le_div_iff₀ (transferOp_pos_cylinder seq m (m + n)
      (Finset.Icc_subset_Icc le_rfl (by omega) : Λ₀ ⊆ _) _ y),
      show (cylinder Λ₀ (patch Λ₀ x ζ)).indicator (1 : (ℤ → S) → ℝ) = fun w ↦
        ∑ η : (Λ₁ \ Λ₀ : Finset ℤ) → S,
          (cylinder Λ₁ (patch (Λ₁ \ Λ₀) (patch Λ₀ x ζ) η)).indicator 1 w from
        funext fun w ↦ cylinder_indicator_partition (Finset.Icc_subset_Icc le_rfl (by omega)) _ w,
      transferOp_sum, transferOp_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun η _ ↦ (le_div_iff₀ (transferOp_pos_cylinder seq m (m + n)
      (Finset.Icc_subset_Icc le_rfl (by omega) : Λ₁ ⊆ _) _ y)).mp
      (rhoAt_le_ratio_cylinder seq m n (k + 1) x y _)

/-- Global ratio function $\rho_k^{(n)}(x,y) = \inf_{m \ge 0} \rho_{m,k}^{(n)}(x,y)$. -/
noncomputable def rho (seq : SpecSeq ℤ S) (n : ℕ) (k : ℤ) (x y : ℤ → S) : ℝ :=
  sInf (Set.range fun m : ℕ ↦ rhoAt seq m n k x y)
/-- Definitional unfolding of `rho`. -/
theorem rho_def (seq : SpecSeq ℤ S) (n : ℕ) (k : ℤ) (x y : ℤ → S) :
    rho seq n k x y = sInf (Set.range fun m : ℕ ↦ rhoAt seq m n k x y) := by rfl
/-- Nonnegativity of `rho`. -/
theorem rho_nonneg (seq : SpecSeq ℤ S) (n : ℕ) (k : ℤ) (x y : ℤ → S) :
    0 ≤ rho seq n k x y := Real.sInf_nonneg fun _ ⟨m, hm⟩ ↦ hm ▸ rhoAt_nonneg seq m n k x y
/-- Upper-bound property `rho seq n k x y ≤ rhoAt seq m n k x y`. -/
theorem rho_le_rhoAt (seq : SpecSeq ℤ S) (m n : ℕ) (k : ℤ) (x y : ℤ → S) :
    rho seq n k x y ≤ rhoAt seq m n k x y :=
  csInf_le ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ rhoAt_nonneg seq i n k x y⟩ ⟨m, rfl⟩
/-- Bridge between `rhoAt seq 0 n 0` and finite-volume specification kernel ratios. -/
theorem rhoAt_mul_le_piSet_div [Nonempty S] {V : Specification ℤ S} {seq : SpecSeq ℤ S}
    (hfor : seq.IsFor V) (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ)) (n : ℕ) (x y : ℤ → S) :
    rhoAt seq 0 n 0 x y * rhoAt seq 0 n 0 y x ≤
      V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x /
      V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) y := by
  let c0 : (ℤ → S) → ℝ := (cylinder ({0} : Finset ℤ) x).indicator 1
  have hpi : ∀ z : ℤ → S, V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) z =
      transferOp seq 0 n c0 z / transferOp seq 0 n (fun _ ↦ 1) z := fun z ↦ by
    simp only [Specification.piSet_apply, Specification.piEval_apply, transferOp_apply,
      Nat.cast_zero, mul_one, c0, sumOutside_eq_sum_patch, Finset.sum_div]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    have hphi := (SpecSeq.isFor_iff seq V).mp hfor n (patch (Finset.Icc (0 : ℤ) (n : ℤ)) z ζ)
    rw [hΛ n, show Finset.range (n + 1) = Finset.Icc 0 n by
      ext i; simp only [Finset.mem_range, Finset.mem_Icc]; omega] at hphi
    rw [hphi, sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl _ z ζ), sumOutside_eq_sum_patch,
      div_mul_eq_mul_div]
  have hsub0 : ({0} : Finset ℤ) ⊆ Finset.Icc ((0 : ℕ) : ℤ) (n : ℤ) :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg n⟩)
  have hCx := transferOp_pos_cylinder seq 0 n hsub0 x x
  have hCy := transferOp_pos_cylinder seq 0 n hsub0 x y
  rw [hpi x, hpi y, div_div_div_eq, mul_comm (transferOp seq 0 n (fun _ ↦ 1) x), ← div_mul_div_comm]
  refine mul_le_mul (by
      have h := rhoAt_le_ratio_cylinder seq 0 n 0 x y x
      rwa [show Finset.Icc ((0 : ℕ) : ℤ) ((0 + 0 : ℕ) : ℤ) = ({0} : Finset ℤ) by ext i; simp,
        Nat.cast_zero, zero_add] at h) ?_ (rhoAt_nonneg seq 0 n 0 y x) (div_nonneg hCx.le hCy.le)
  simpa [rhoAt_of_neg seq 0 n (k := -1) (by norm_num)] using rhoAt_zero_le_neg_one seq 0 n y x
end TransferOperators

/-! ### Lemma 3.2: Single-step ratio recursion lower bound -/

section Lemma32
variable {S : Type*} [MeasurableSpace S]
private lemma f_eq_splice (seq : SpecSeq ℤ S) (hΛ : ∀ j, seq.Λ j = Finset.Icc (0 : ℤ) (j : ℤ))
    (m : ℕ) (u v : ℤ → S) :
    seq.f m (fun i ↦ if 0 ≤ i ∧ i < (m : ℤ) then v i else u i) = seq.f m u := by
  by_cases hm : m = 0
  · subst hm; congr 1; ext i; simp [show ¬ (0 ≤ i ∧ i < 0) by omega]
  · refine seq.f_eq_of_agreeOn_compl (m := m - 1) (by omega) (agreeOn_iff.mpr fun i hi ↦ ?_)
    rw [hΛ (m - 1)] at hi; simp [show ¬ (0 ≤ i ∧ i < (m : ℤ)) from fun h ↦ hi (by simp; omega)]
private noncomputable def fmInf (seq : SpecSeq ℤ S) (A : Set ℤ) (x : ℤ → S) (m j : ℕ)
    (w : ℤ → S) : ℝ :=
  sInf {r : ℝ | ∃ z : ℤ → S, agreeOn A z x ∧
    agreeOn (Set.Icc (0 : ℤ) ((m + j : ℕ) : ℤ)) z w ∧ r = seq.f m z}
private lemma fmInf_set_nonempty (seq : SpecSeq ℤ S) {A : Set ℤ} (hA : A ⊆ Set.Iio (0 : ℤ))
    (x : ℤ → S) (m j : ℕ) (w : ℤ → S) :
    {r : ℝ | ∃ z : ℤ → S, agreeOn A z x ∧
      agreeOn (Set.Icc (0 : ℤ) ((m + j : ℕ) : ℤ)) z w ∧ r = seq.f m z}.Nonempty := by
  classical let z : ℤ → S := fun i ↦ if i ∈ A then x i else w i
  refine ⟨seq.f m z, z, agreeOn_iff.mpr fun i hi ↦ by simp [z, hi], agreeOn_iff.mpr fun i hi ↦ ?_,
    rfl⟩
  simp [z, show i ∉ A from fun h ↦ by
    have := hA h; simp only [Set.mem_Icc, Set.mem_Iio] at hi this; omega]
private lemma fmInf_eq_of_agreeOn (seq : SpecSeq ℤ S)
    (hΛ : ∀ j, seq.Λ j = Finset.Icc (0 : ℤ) (j : ℤ)) {A : Set ℤ} (hA : A ⊆ Set.Iio (0 : ℤ))
    (x : ℤ → S) (m j : ℕ) {w₁ w₂ : ℤ → S}
    (hw : agreeOn (Set.Icc (m : ℤ) ((m + j : ℕ) : ℤ)) w₁ w₂) :
    fmInf seq A x m j w₁ = fmInf seq A x m j w₂ := by
  have hsub : ∀ {u v : ℤ → S}, agreeOn (Set.Icc (m : ℤ) ((m + j : ℕ) : ℤ)) u v →
      {r : ℝ | ∃ z : ℤ → S, agreeOn A z x ∧
        agreeOn (Set.Icc (0 : ℤ) ((m + j : ℕ) : ℤ)) z u ∧ r = seq.f m z} ⊆
      {r : ℝ | ∃ z : ℤ → S, agreeOn A z x ∧
        agreeOn (Set.Icc (0 : ℤ) ((m + j : ℕ) : ℤ)) z v ∧ r = seq.f m z} := by
    rintro u v huv _ ⟨z, hzA, hzu, rfl⟩
    refine ⟨fun i ↦ if 0 ≤ i ∧ i < (m : ℤ) then v i else z i, agreeOn_iff.mpr fun i hiA ↦ ?_,
      agreeOn_iff.mpr fun i hiI ↦ ?_, (f_eq_splice seq hΛ m z v).symm⟩
    · have : i < 0 := hA hiA; simp [show ¬ (0 ≤ i ∧ i < (m : ℤ)) by omega, agreeOn_iff.mp hzA i hiA]
    · by_cases hlt : i < (m : ℤ)
      · simp [(Set.mem_Icc.mp hiI).1, hlt]
      · simp [show ¬ (0 ≤ i ∧ i < (m : ℤ)) by omega, agreeOn_iff.mp hzu i hiI,
          agreeOn_iff.mp huv i (by simp only [Set.mem_Icc] at hiI ⊢; omega)]
  exact congrArg sInf (Set.Subset.antisymm (hsub hw) (hsub (agreeOn_symm hw)))
variable [Fintype S] [Nonempty S]
private lemma transferOp_block_ge (seq : SpecSeq ℤ S)
    (hΛ : ∀ j, seq.Λ j = Finset.Icc (0 : ℤ) (j : ℤ)) (m n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n)
    (x y z₀ : ℤ → S) {g : (ℤ → S) → ℝ} (hg_nn : ∀ w, 0 ≤ g w)
    (hg_dep : ∀ u v, agreeOn (Set.Icc (m : ℤ) ((m + r : ℕ) : ℤ)) u v → g u = g v) :
    let Λr := Finset.Icc (m : ℤ) ((m + r : ℕ) : ℤ)
    rhoAt seq (m + 1) (n - 1) ((r : ℤ) - 1) x y *
      transferOp seq (m + 1) (m + n) (fun w ↦ g w * (cylinder Λr z₀).indicator 1 w)
        (updateCoord y (m : ℤ) (z₀ (m : ℤ))) ≤
    transferOp seq (m + 1) (m + n) (fun w ↦ g w * (cylinder Λr z₀).indicator 1 w)
      (updateCoord x (m : ℤ) (z₀ (m : ℤ))) := by
  intro Λr; let Λr' := Finset.Icc ((m + 1 : ℕ) : ℤ) ((m + r : ℕ) : ℤ)
  have hrewrite : ∀ u : ℤ → S,
      transferOp seq (m + 1) (m + n) (fun w ↦ g w * (cylinder Λr z₀).indicator 1 w)
        (updateCoord u (m : ℤ) (z₀ (m : ℤ))) =
      g z₀ * transferOp seq (m + 1) (m + n) ((cylinder Λr' z₀).indicator 1) u := fun u ↦ by
    rw [transferOp_congr_of_agreeOn seq (m + 1) (m + n)
        (h₂ := fun w ↦ g z₀ * (cylinder Λr' z₀).indicator 1 w) fun w hw ↦ by
      have hwm : w (m : ℤ) = z₀ (m : ℤ) := by simpa using agreeOn_iff.mp hw (m : ℤ) (by simp)
      have hiff : w ∈ cylinder Λr z₀ ↔ w ∈ cylinder Λr' z₀ := by
        simp only [SymbolicDynamics.FullShift.mem_cylinder, Λr, Λr', Finset.mem_Icc]
        exact ⟨fun h i hi ↦ h i ⟨by omega, hi.2⟩, fun h i hi ↦
          (eq_or_lt_of_le hi.1).elim (fun e ↦ e ▸ hwm) fun _ ↦ h i ⟨by omega, hi.2⟩⟩
      by_cases hw' : w ∈ cylinder Λr' z₀
      · have hw0 := hiff.mpr hw'
        simp [hw0, hw', hg_dep w z₀ (agreeOn_iff.mpr fun i hi ↦ hw0 i (by simpa [Λr] using hi))]
      · simp [show w ∉ cylinder Λr z₀ from fun h ↦ hw' (hiff.mp h), hw'], transferOp_mul_left]
    congr 1; refine transferOp_updateCoord_eq seq hΛ m n (fun a b hab ↦ ?_) u (z₀ (m : ℤ))
    have hiff : a ∈ cylinder Λr' z₀ ↔ b ∈ cylinder Λr' z₀ := forall₂_congr fun i hi ↦ by
      rw [agreeOn_iff.mp hab i (by simp only [Λr', Finset.mem_Icc] at hi; simp; omega)]
    by_cases ha : a ∈ cylinder Λr' z₀
    · simp [ha, hiff.mp ha]
    · simp [ha, show b ∉ cylinder Λr' z₀ from fun hb ↦ ha (hiff.mpr hb)]
  rw [hrewrite x, hrewrite y, ← mul_assoc, mul_comm (rhoAt _ _ _ _ _ _) (g z₀), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hg_nn z₀); have hmn : m + 1 + (n - 1) = m + n := by omega
  cases r with
  | zero =>
    have hcyl : cylinder Λr' z₀ = Set.univ := by
      ext w; simp only [SymbolicDynamics.FullShift.mem_cylinder, Set.mem_univ, iff_true, Λr',
        Finset.mem_Icc]; intro i hi; omega
    rw [show (cylinder Λr' z₀).indicator (1 : (ℤ → S) → ℝ) = fun _ ↦ 1 by ext w; simp [hcyl],
      show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, rhoAt_of_neg seq (m + 1) (n - 1) (by norm_num), hmn]
    exact (div_mul_cancel₀ _ (transferOp_pos_one seq (m + 1) (m + n) y).ne').le
  | succ r' =>
    have hΛeq : Λr' = Finset.Icc ((m + 1 : ℕ) : ℤ) (((m + 1) + r' : ℕ) : ℤ) := by
      ext i; simp only [Λr', Finset.mem_Icc]; omega
    rw [show ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ) by push_cast; ring, ← le_div_iff₀
      (transferOp_pos_cylinder seq (m + 1) (m + n)
        (Finset.Icc_subset_Icc le_rfl (by omega) : Λr' ⊆ _) z₀ y)]
    have hle := rhoAt_le_ratio_cylinder seq (m + 1) (n - 1) r' x y z₀; rwa [hmn, ← hΛeq] at hle
private lemma abel_sum_Ico (a : ℕ → ℝ) (b : ℤ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    b ((k : ℤ) - 1) * a k + ∑ j ∈ Finset.Ico k n, b (j : ℤ) * (a (j + 1) - a j) =
      b ((n : ℤ) - 1) * a n + ∑ j ∈ Finset.Ico k n, (b ((j : ℤ) - 1) - b (j : ℤ)) * a j := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hkn; simp
  | succ n ih =>
    refine (eq_or_lt_of_le hkn).elim (fun h ↦ by subst h; simp) fun hlt ↦ ?_
    have hle := Nat.lt_succ_iff.mp hlt; rw [Finset.sum_Ico_succ_top hle,
      Finset.sum_Ico_succ_top hle, show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by push_cast; ring]
    linarith [ih hle]
private lemma sum_Ico_sub_succ (a : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    a k + ∑ j ∈ Finset.Ico k n, (a (j + 1) - a j) = a n := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hkn; simp
  | succ n ih =>
    refine (eq_or_lt_of_le hkn).elim (fun h ↦ by subst h; simp) fun hlt ↦ ?_
    have hle := Nat.lt_succ_iff.mp hlt; rw [Finset.sum_Ico_succ_top hle]; linarith [ih hle]
/-- Local single-step ratio recursion lower bound at fixed starting index `m`. -/
theorem lem_rb1_at (seq : SpecSeq ℤ S) (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ))
    {A : Set ℤ} (hA : A ⊆ Set.Iio (0 : ℤ)) {x y : ℤ → S} (hxy : agreeOn A x y) {v : ℕ → ℝ}
    (hv_le : ∀ k i, v k ≤ ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
    (m n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    v k * rhoAt seq (m + 1) (n - 1) ((k : ℤ) - 1) x y +
      ∑ j ∈ Finset.Ico k n, (v (j + 1) - v j) * rhoAt seq (m + 1) (n - 1) (j : ℤ) x y ≤
      rhoAt seq m n (k : ℤ) x y := by
  rw [rhoAt_of_nat]; refine le_csInf ⟨_, fun _ ↦ Classical.arbitrary S, rfl⟩ ?_; rintro _ ⟨ζ, rfl⟩
  let Λk := Finset.Icc (m : ℤ) ((m + k : ℕ) : ℤ); let z₀ := patch Λk x ζ; let Cζ := cylinder Λk z₀
  have hmΛ : (m : ℤ) ∈ Λk := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  let x' := updateCoord x (m : ℤ) (z₀ (m : ℤ)); let y' := updateCoord y (m : ℤ) (z₀ (m : ℤ))
  let ρ : ℤ → ℝ := fun r ↦ rhoAt seq (m + 1) (n - 1) r x y
  let fm : ℕ → (ℤ → S) → ℝ := fun j ↦ fmInf seq A x m j
  let Tx : ((ℤ → S) → ℝ) → ℝ := fun g ↦
    transferOp seq (m + 1) (m + n) (fun w ↦ g w * Cζ.indicator 1 w) x'
  let Ty : ((ℤ → S) → ℝ) → ℝ := fun g ↦
    transferOp seq (m + 1) (m + n) (fun w ↦ g w * Cζ.indicator 1 w) y'
  rw [le_div_iff₀ (transferOp_pos_cylinder seq m (m + n)
    (Finset.Icc_subset_Icc le_rfl (by omega)) _ y)]
  have hstep1 : Tx (fm k) + ∑ j ∈ Finset.Ico k n, Tx (fun w ↦ fm (j + 1) w - fm j w) ≤
      Tx (seq.f m) := by
    rw [show Tx (fm k) + ∑ j ∈ Finset.Ico k n, Tx (fun w ↦ fm (j + 1) w - fm j w) = Tx (fm n) by
      dsimp only [Tx]; rw [← transferOp_sum, ← transferOp_add]
      exact transferOp_congr_of_agreeOn seq (m + 1) (m + n) fun w _ ↦ by
        rw [← Finset.sum_mul, ← add_mul, sum_Ico_sub_succ (fun j ↦ fm j w) hk]]
    refine transferOp_mono_of_agreeOn seq (m + 1) (m + n) fun w hw ↦ mul_le_mul_of_nonneg_right
      (show fmInf seq A x m n w ≤ seq.f m w from csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦
        hr ▸ seq.nonneg m _⟩ ⟨w, agreeOn_iff.mpr fun i hiA ↦ ?_, agreeOn_refl _ w, rfl⟩)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have : i < 0 := hA hiA
    rw [agreeOn_iff.mp hw i (by simp; omega)]; exact updateCoord_of_ne (by omega)
  have hstep2_j : ∀ j ∈ Finset.Ico k n,
      ρ (j : ℤ) * Ty (fun w ↦ fm (j + 1) w - fm j w) ≤ Tx (fun w ↦ fm (j + 1) w - fm j w) := by
    intro j hj; have hkj := (Finset.mem_Ico.mp hj).1; have hjn := (Finset.mem_Ico.mp hj).2
    let Λj := Finset.Icc (m : ℤ) ((m + (j + 1) : ℕ) : ℤ)
    have hsplit : ∀ u : ℤ → S,
        transferOp seq (m + 1) (m + n) (fun w ↦ (fm (j + 1) w - fm j w) * Cζ.indicator 1 w) u =
        ∑ η : (Λj \ Λk : Finset ℤ) → S, transferOp seq (m + 1) (m + n) (fun w ↦
          (fm (j + 1) w - fm j w) * (cylinder Λj (patch (Λj \ Λk) z₀ η)).indicator 1 w) u :=
      fun u ↦ by
        rw [← transferOp_sum]; exact transferOp_congr_of_agreeOn seq (m + 1) (m + n) fun w _ ↦ by
          rw [cylinder_indicator_partition (Finset.Icc_subset_Icc le_rfl (by omega) : Λk ⊆ Λj) z₀ w,
            Finset.mul_sum]
    dsimp only [Tx, Ty]; rw [hsplit x', hsplit y', Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ ↦ ?_
    have hzm : patch (Λj \ Λk) z₀ η (m : ℤ) = z₀ (m : ℤ) := patch_of_notMem (by simp [hmΛ])
    have hnn : ∀ w, 0 ≤ fm (j + 1) w - fm j w := fun w ↦ sub_nonneg.mpr (csInf_le_csInf
      ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ seq.nonneg m _⟩ (fmInf_set_nonempty seq hA x m (j + 1) w)
      fun _ ⟨z, hzA, hzw, hr⟩ ↦ ⟨z, hzA,
        agreeOn_mono (Set.Icc_subset_Icc le_rfl (by omega)) hzw, hr⟩)
    have hdep : ∀ u v, agreeOn (Set.Icc (m : ℤ) ((m + (j + 1) : ℕ) : ℤ)) u v →
        fm (j + 1) u - fm j u = fm (j + 1) v - fm j v := fun u v huv ↦ by
      dsimp only [fm]; rw [fmInf_eq_of_agreeOn seq hΛ hA x m (j + 1) huv,
        fmInf_eq_of_agreeOn seq hΛ hA x m j
          (agreeOn_mono (Set.Icc_subset_Icc le_rfl (by omega)) huv)]
    simpa only [ρ, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, hzm, Λj, x', y']
      using transferOp_block_ge seq hΛ m n (j + 1) hn hjn x y (patch (Λj \ Λk) z₀ η) hnn hdep
  have hstep3 : ρ ((n : ℤ) - 1) * Ty (fm n) +
      ∑ j ∈ Finset.Ico k n, (ρ ((j : ℤ) - 1) - ρ (j : ℤ)) * Ty (fm j) ≤ Tx (seq.f m) := by
    rw [← abel_sum_Ico (fun j ↦ Ty (fm j)) ρ hk]
    simp_rw [show ∀ j, Ty (fm (j + 1)) - Ty (fm j) = Ty (fun w ↦ fm (j + 1) w - fm j w) from
      fun j ↦ by dsimp only [Ty]; rw [← transferOp_sub]; congr 1; ext w; ring]
    exact (add_le_add (transferOp_block_ge seq hΛ m n k hn hk x y z₀ (g := fm k)
      (fun _ ↦ Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ seq.nonneg m _)
      (fun _ _ h ↦ fmInf_eq_of_agreeOn seq hΛ hA x m k h))
      (Finset.sum_le_sum hstep2_j)).trans hstep1
  have hTy_v : ∀ j : ℕ, v j * Ty (seq.f m) ≤ Ty (fm j) := fun j ↦ by
    dsimp only [Ty]; rw [← transferOp_mul_left]
    refine transferOp_mono_of_agreeOn seq (m + 1) (m + n) fun w hw ↦ ?_; rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_csInf (fmInf_set_nonempty seq hA x m j w)
      fun _ ⟨_, hzA, hzw, hr⟩ ↦ hr ▸ (le_div_iff₀ (seq.pos m w)).mp ((hv_le j m).trans
        (ratioInf_le_div (seq.nonneg m) (agreeOn_iff.mpr fun i hi ↦ hi.elim (fun hiA ↦ ?_)
          (agreeOn_iff.mp hzw i))))) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have : i < 0 := hA hiA
    have hwi : w i = x i := by
      rw [agreeOn_iff.mp hw i (by simp; omega)]; dsimp only [y']
      rw [updateCoord_of_ne (by omega), ← agreeOn_iff.mp hxy i hiA]
    exact (agreeOn_iff.mp hzA i hiA).trans hwi.symm
  have hstep4 : (ρ ((n : ℤ) - 1) * v n +
      ∑ j ∈ Finset.Ico k n, (ρ ((j : ℤ) - 1) - ρ (j : ℤ)) * v j) * Ty (seq.f m) ≤ Tx (seq.f m) := by
    rw [add_mul, Finset.sum_mul, mul_assoc]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hTy_v n) (rhoAt_nonneg _ _ _ _ _ _))
      (Finset.sum_le_sum fun j hj ↦ by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (hTy_v j) ?_
        have := (Finset.mem_Ico.mp hj).2
        simpa [ρ] using sub_nonneg.mpr (rhoAt_mono_k seq (m + 1) (n - 1)
          (k := (j : ℤ) - 1) (by omega) (by omega) x y))).trans hstep3
  rw [← abel_sum_Ico v ρ hk] at hstep4
  rw [transferOp_step_cylinder seq m n hmΛ z₀ x, transferOp_step_cylinder seq m n hmΛ z₀ y,
    show v k * ρ ((k : ℤ) - 1) + ∑ j ∈ Finset.Ico k n, (v (j + 1) - v j) * ρ (j : ℤ) =
      ρ ((k : ℤ) - 1) * v k + ∑ j ∈ Finset.Ico k n, ρ (j : ℤ) * (v (j + 1) - v j) by
    rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  exact hstep4
/-- Global single-step ratio recursion lower bound for `rho`. -/
theorem lem_rb1 (seq : SpecSeq ℤ S) (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ))
    {A : Set ℤ} (hA : A ⊆ Set.Iio (0 : ℤ)) {x y : ℤ → S} (hxy : agreeOn A x y)
    {v : ℕ → ℝ} (hv_mono : Monotone v) (hv_pos : ∀ k, 0 < v k)
    (hv_le : ∀ k i, v k ≤ ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
    (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    v k * rho seq (n - 1) ((k : ℤ) - 1) x y +
      ∑ j ∈ Finset.Ico k n, (v (j + 1) - v j) * rho seq (n - 1) (j : ℤ) x y ≤
      rho seq n (k : ℤ) x y := by
  rw [rho_def]; refine le_csInf ⟨rhoAt seq 0 n (k : ℤ) x y, 0, rfl⟩ ?_; rintro _ ⟨m, rfl⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left (rho_le_rhoAt seq (m + 1) (n - 1) _ x y)
      (hv_pos k).le) (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (rho_le_rhoAt seq (m + 1) (n - 1) _ x y) (sub_nonneg.mpr (hv_mono (Nat.le_succ j))))).trans
    (lem_rb1_at seq hΛ hA hxy hv_le m n k hn hk)
end Lemma32

/-! ### Recursive sequence `rbRec` and Lemma 3.3 -/

section Lemma33

/-- Recursive sequence $p_k^{(n)}$ governed by the ratio-bound recursion. -/
def rbRec (v : ℕ → ℝ) : ℕ → ℤ → ℝ
  | 0, k => if k < 0 then 1 else if k = 0 then v 0 else 0
  | n + 1, k => if k < 0 then 1
    else if k ≤ (n + 1 : ℤ) then v k.toNat * rbRec v n (k - 1) +
      ∑ j ∈ Finset.Ico k.toNat (n + 1), (v (j + 1) - v j) * rbRec v n (j : ℤ)
    else 0
/-- Evaluation of `rbRec` at `n = 0`. -/
@[simp] theorem rbRec_zero (v : ℕ → ℝ) (k : ℤ) :
    rbRec v 0 k = if k < 0 then 1 else if k = 0 then v 0 else 0 := by rfl
/-- Evaluation of `rbRec` at `n + 1`. -/
theorem rbRec_succ (v : ℕ → ℝ) (n : ℕ) (k : ℤ) :
    rbRec v (n + 1) k = if k < 0 then 1 else if k ≤ (n + 1 : ℤ) then
      v k.toNat * rbRec v n (k - 1) +
        ∑ j ∈ Finset.Ico k.toNat (n + 1), (v (j + 1) - v j) * rbRec v n (j : ℤ) else 0 := by rfl
/-- `rbRec v n k = 1` for all negative `k` (in particular `k = -1`). -/
@[simp] theorem rbRec_of_neg (v : ℕ → ℝ) (n : ℕ) {k : ℤ} (hk : k < 0) :
    rbRec v n k = 1 := by cases n <;> simp [rbRec_succ, hk]
/-- Evaluation of `rbRec v (n + 1) k` for natural `k ≤ n + 1`. -/
theorem rbRec_succ_nat (v : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n + 1) :
    rbRec v (n + 1) (k : ℤ) = v k * rbRec v n ((k : ℤ) - 1) +
      ∑ j ∈ Finset.Ico k (n + 1), (v (j + 1) - v j) * rbRec v n (j : ℤ) := by
  have hk' : (k : ℤ) ≤ (n + 1 : ℤ) := by exact_mod_cast hk
  rw [rbRec_succ, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hk' h]
  simp only [Int.toNat_natCast]
/-- Nonnegativity of `rbRec v n k` for monotone positive `v`. -/
theorem rbRec_nonneg {v : ℕ → ℝ} (hv_mono : Monotone v) (hv_pos : ∀ k, 0 < v k)
    (n : ℕ) (k : ℤ) : 0 ≤ rbRec v n k := by
  induction n generalizing k with
  | zero => rw [rbRec_zero]; split_ifs <;> [exact zero_le_one; exact (hv_pos 0).le; exact le_rfl]
  | succ n ih =>
    rw [rbRec_succ]; split_ifs <;> first | exact zero_le_one | exact le_rfl |
      exact add_nonneg (mul_nonneg (hv_pos _).le (ih _))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hv_mono (Nat.le_succ j))) (ih _))
/-- Upper bound `rbRec v n k ≤ 1` when `v` is monotone with `0 < v k ≤ 1`. -/
theorem rbRec_le_one {v : ℕ → ℝ} (hv_mono : Monotone v) (hv_pos : ∀ k, 0 < v k)
    (hv_le_one : ∀ k, v k ≤ 1) (n : ℕ) (k : ℤ) : rbRec v n k ≤ 1 := by
  induction n generalizing k with
  | zero => rw [rbRec_zero]; split_ifs <;> [exact le_rfl; exact hv_le_one 0; exact zero_le_one]
  | succ n ih =>
    rw [rbRec_succ]; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one |
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) (hv_pos _).le)
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih _)
          (sub_nonneg.mpr (hv_mono (Nat.le_succ j))))).trans
        (by simp only [mul_one]; exact (sum_Ico_sub_succ v (by omega)).le.trans (hv_le_one _))
/-- Monotonicity of `rbRec v n k` in `n` for all `k : ℤ`. -/
theorem rbRec_mono_n {v : ℕ → ℝ} (hv_mono : Monotone v) (hv_pos : ∀ k, 0 < v k)
    (n : ℕ) (k : ℤ) : rbRec v n k ≤ rbRec v (n + 1) k := by
  induction n generalizing k with
  | zero =>
    rw [rbRec_zero]; split_ifs with h1 h2
    · rw [rbRec_of_neg _ _ h1]
    · subst h2; rw [show rbRec v 1 0 = v 0 * rbRec v 0 (-1) + (v 1 - v 0) * rbRec v 0 0 by
        simpa using rbRec_succ_nat v 0 0 (Nat.zero_le 1), rbRec_of_neg v 0 (by norm_num),
        show rbRec v 0 0 = v 0 by simp]; nlinarith [hv_mono (Nat.zero_le 1), hv_pos 0]
    · exact rbRec_nonneg hv_mono hv_pos 1 k
  | succ n ih =>
    by_cases hneg : k < 0
    · simp [hneg]
    · by_cases hkn : k ≤ (n + 1 : ℤ)
      · lift k to ℕ using (not_lt.mp hneg); have hkn' : k ≤ n + 1 := by exact_mod_cast hkn
        rw [rbRec_succ_nat v n k hkn', rbRec_succ_nat v (n + 1) k (by omega),
          Finset.sum_Ico_succ_top hkn']
        linarith [mul_nonneg (sub_nonneg.mpr (hv_mono (Nat.le_succ (n + 1))))
          (rbRec_nonneg hv_mono hv_pos (n + 1) ((n + 1 : ℕ) : ℤ)),
          mul_le_mul_of_nonneg_left (ih ((k : ℤ) - 1)) (hv_pos k).le,
          Finset.sum_le_sum (s := Finset.Ico k (n + 1)) fun j _ ↦ mul_le_mul_of_nonneg_left
            (ih (j : ℤ)) (sub_nonneg.mpr (hv_mono (Nat.le_succ j)))]
      · rw [rbRec_succ v n k, ite_eq_right_iff.mpr fun h ↦ absurd h hneg,
          ite_eq_right_iff.mpr fun h ↦ absurd h hkn]; exact rbRec_nonneg hv_mono hv_pos (n + 2) k
/-- Convergence of `n ↦ rbRec v n k` for every `k : ℤ`. -/
theorem exists_tendsto_rbRec {v : ℕ → ℝ} (hv_mono : Monotone v) (hv_pos : ∀ k, 0 < v k)
    (hv_le_one : ∀ k, v k ≤ 1) (k : ℤ) : ∃ p : ℝ, Tendsto (fun n ↦ rbRec v n k) atTop (𝓝 p) :=
  ⟨⨆ n, rbRec v n k, tendsto_atTop_ciSup
    (monotone_nat_of_le_succ fun n ↦ rbRec_mono_n hv_mono hv_pos n k)
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ rbRec_le_one hv_mono hv_pos hv_le_one n k⟩⟩

/-- Partial sum $\sum_{k=0}^n \prod_{j=0}^k v_j$ of cumulative products. -/
def rbPartialSum (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∏ j ∈ Finset.range (k + 1), v j
/-- Definitional unfolding of `rbPartialSum`. -/
theorem rbPartialSum_def (v : ℕ → ℝ) (n : ℕ) :
    rbPartialSum v n = ∑ k ∈ Finset.range (n + 1), ∏ j ∈ Finset.range (k + 1), v j := by rfl
/-- Nonnegativity of `rbPartialSum` for nonnegative `v`. -/
theorem rbPartialSum_nonneg {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) (n : ℕ) : 0 ≤ rbPartialSum v n :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun j _ ↦ hv j
/-- Monotonicity of `rbPartialSum` for nonnegative `v`. -/
theorem rbPartialSum_mono {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) : Monotone (rbPartialSum v) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [rbPartialSum_def v (n + 1), Finset.sum_range_succ, ← rbPartialSum_def]
    linarith [Finset.prod_nonneg (s := Finset.range (n + 2)) fun j _ ↦ hv j]
/-- Convergence of `n ↦ rbPartialSum v n / (1 + rbPartialSum v n)` for nonnegative `v`. -/
theorem exists_tendsto_rbPartialSum_div {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) :
    ∃ L : ℝ, Tendsto (fun n ↦ rbPartialSum v n / (1 + rbPartialSum v n)) atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciSup (fun a b hab ↦ by
    rw [div_le_div_iff₀ (by linarith [rbPartialSum_nonneg hv a])
      (by linarith [rbPartialSum_nonneg hv b])]; nlinarith [rbPartialSum_mono hv hab])
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ (div_le_one (by linarith [rbPartialSum_nonneg hv n])).mpr
      (by linarith)⟩⟩
/-- Convergence and lower bound for `rbRec v n 0` via cumulative-product partial sums. -/
theorem lem_rb2 {v : ℕ → ℝ} (hv_mono : Monotone v) (hv_pos : ∀ k, 0 < v k)
    (hv_le_one : ∀ k, v k ≤ 1) :
    ∃ p₀ L : ℝ, Tendsto (fun n ↦ rbRec v n 0) atTop (𝓝 p₀) ∧
      Tendsto (fun n ↦ rbPartialSum v n / (1 + rbPartialSum v n)) atTop (𝓝 L) ∧
      L ≤ p₀ ∧ ∀ m : ℕ, rbPartialSum v m / (1 + rbPartialSum v m) ≤ p₀ := by
  let p : ℤ → ℝ := fun k ↦ ⨆ n, rbRec v n k
  have hp_tend : ∀ k : ℤ, Tendsto (fun n ↦ rbRec v n k) atTop (𝓝 (p k)) := fun k ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ rbRec_mono_n hv_mono hv_pos n k)
      ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ rbRec_le_one hv_mono hv_pos hv_le_one n k⟩
  have hp_diff : ∀ k : ℕ, p (k : ℤ) - p ((k + 1 : ℕ) : ℤ) =
      v k * (p ((k : ℤ) - 1) - p (k : ℤ)) := fun k ↦
    tendsto_nhds_unique (((hp_tend (k : ℤ)).comp (tendsto_add_atTop_nat 1)).sub
      ((hp_tend ((k + 1 : ℕ) : ℤ)).comp (tendsto_add_atTop_nat 1)))
      ((((hp_tend ((k : ℤ) - 1)).sub (hp_tend (k : ℤ))).const_mul (v k)).congr' (by
        filter_upwards [Filter.eventually_ge_atTop k] with n hn; dsimp only [Function.comp_def]
        rw [rbRec_succ_nat v n k (by omega), rbRec_succ_nat v n (k + 1) (by omega),
          show Finset.Ico k (n + 1) = insert k (Finset.Ico (k + 1) (n + 1)) by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by push_cast; ring]
        ring))
  have hp_prod : ∀ k : ℕ, p (k : ℤ) - p ((k + 1 : ℕ) : ℤ) =
      (1 - p 0) * ∏ j ∈ Finset.range (k + 1), v j := fun k ↦ by
    induction k with
    | zero =>
      have h0 := hp_diff 0; have h1 : p (-1) = 1 := tendsto_nhds_unique (hp_tend (-1)) (by simp)
      simp only [Nat.cast_zero, zero_sub, h1, zero_add, Finset.range_one, Finset.prod_singleton]
        at h0 ⊢; linarith
    | succ k ih =>
      rw [hp_diff (k + 1), show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by push_cast; ring, ih,
        Finset.prod_range_succ v (k + 1)]; ring
  have hp_fin : ∀ m : ℕ, rbPartialSum v m / (1 + rbPartialSum v m) ≤ p 0 := fun m ↦ by
    have htel : p 0 - p ((m + 1 : ℕ) : ℤ) = (1 - p 0) * rbPartialSum v m := by
      rw [rbPartialSum_def, Finset.mul_sum, ← Finset.sum_congr rfl fun k _ ↦ hp_prod k]
      induction m with | zero => simp | succ m ihm => rw [Finset.sum_range_succ, ← ihm]; ring
    rw [div_le_iff₀ (by linarith [rbPartialSum_nonneg (fun k ↦ (hv_pos k).le) m])]
    nlinarith [ge_of_tendsto' (hp_tend ((m + 1 : ℕ) : ℤ)) (rbRec_nonneg hv_mono hv_pos · _)]
  obtain ⟨L, hL⟩ := exists_tendsto_rbPartialSum_div (fun k ↦ (hv_pos k).le)
  exact ⟨p 0, L, hp_tend 0, hL, le_of_tendsto' hL hp_fin, hp_fin⟩
end Lemma33

/-! ### Repaired Proposition 3.1 -/

section RepairedProp31
variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]

private lemma weighted_sqrt_cs {ι : Type*} (s : Finset ι) {c₀ a₀ b₀ : ℝ} {c a b : ι → ℝ}
    (hc₀ : 0 ≤ c₀) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hc : ∀ j ∈ s, 0 ≤ c j) (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j) :
    c₀ * Real.sqrt (a₀ * b₀) + ∑ j ∈ s, c j * Real.sqrt (a j * b j) ≤
      Real.sqrt ((c₀ * a₀ + ∑ j ∈ s, c j * a j) * (c₀ * b₀ + ∑ j ∈ s, c j * b j)) := by
  classical
  let S' : Finset (Option ι) := insert none (s.map ⟨some, Option.some_injective _⟩)
  let c' := Option.elim' c₀ c; let a' := Option.elim' a₀ a; let b' := Option.elim' b₀ b
  have hm : ∀ o ∈ S', 0 ≤ c' o ∧ 0 ≤ a' o ∧ 0 ≤ b' o := fun o ho ↦
    (Finset.mem_insert.mp ho).elim (fun h ↦ h ▸ ⟨hc₀, ha₀, hb₀⟩) fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨j, hj, rfl⟩; exact ⟨hc j hj, ha j hj, hb j hj⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S'
    (fun o ↦ Real.sqrt (c' o * a' o)) (fun o ↦ Real.sqrt (c' o * b' o))
  rw [Finset.sum_congr rfl fun o ho ↦ by
      rw [← Real.sqrt_mul (mul_nonneg (hm o ho).1 (hm o ho).2.1),
        show (c' o * a' o) * (c' o * b' o) = (c' o * c' o) * (a' o * b' o) by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (hm o ho).1],
    Finset.sum_congr rfl fun o ho ↦ Real.sq_sqrt (mul_nonneg (hm o ho).1 (hm o ho).2.1),
    Finset.sum_congr rfl fun o ho ↦ Real.sq_sqrt (mul_nonneg (hm o ho).1 (hm o ho).2.2)] at hcs
  have hnot : (none : Option ι) ∉ s.map ⟨some, Option.some_injective _⟩ := by simp
  dsimp only [S'] at hcs; simp only [Finset.sum_insert hnot, Finset.sum_map,
    Function.Embedding.coeFn_mk, c', a', b', Option.elim'_none, Option.elim'_some] at hcs
  exact Real.le_sqrt_of_sq_le hcs
private lemma v_zero_le_rhoAt_zero (seq : SpecSeq ℤ S)
    (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ)) {A : Set ℤ} (hA : A ⊆ Set.Iio (0 : ℤ))
    {x y : ℤ → S} (hxy : agreeOn A x y) {v : ℕ → ℝ}
    (hv_le : ∀ k i, v k ≤ ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
    (m : ℕ) : v 0 ≤ rhoAt seq m 0 0 x y := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, rhoAt_of_nat]
  refine le_csInf ⟨_, fun _ ↦ Classical.arbitrary S, rfl⟩ ?_; rintro _ ⟨ζ, rfl⟩; dsimp only
  let Λm := Finset.Icc (m : ℤ) ((m + 0 : ℕ) : ℤ); have hΛm : Λm = {(m : ℤ)} := by ext i; simp [Λm]
  have heval : ∀ u : ℤ → S, transferOp seq m (m + 0) ((cylinder Λm (patch Λm x ζ)).indicator 1) u =
      seq.f m (patch Λm u ζ) := fun u ↦ by
    rw [transferOp_apply, sumOutside_eq_sum_patch, Finset.sum_eq_single ζ]
    · rw [Set.indicator_of_mem (fun i hi ↦ by rw [patch_of_mem hi, patch_of_mem hi]),
        Pi.one_apply, mul_one, show Finset.Icc m (m + 0) = {m} by simp, Finset.prod_singleton]
    · exact fun _ _ hξ ↦ by rw [Set.indicator_of_notMem (fun hm ↦ hξ (funext fun i ↦ by
        have h1 := hm i.1 i.2; rwa [patch_of_mem i.2, patch_of_mem i.2] at h1)), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ ζ) h
  change v 0 ≤ transferOp seq m (m + 0) ((cylinder Λm (patch Λm x ζ)).indicator 1) x /
    transferOp seq m (m + 0) ((cylinder Λm (patch Λm x ζ)).indicator 1) y
  rw [heval x, heval y, ← f_eq_splice seq hΛ m (patch Λm x ζ) (patch Λm y ζ)]
  refine (hv_le 0 m).trans (ratioInf_le_div (seq.nonneg m) (agreeOn_iff.mpr fun i hi ↦ ?_))
  rcases hi with hiA | hiI
  · have : i < 0 := hA hiA; simp [show ¬ (0 ≤ i ∧ i < (m : ℤ)) by omega,
      patch_of_notMem (show i ∉ Λm by rw [hΛm]; simp; omega), agreeOn_iff.mp hxy i hiA]
  · by_cases hlt : i < (m : ℤ)
    · simp [(Set.mem_Icc.mp hiI).1, hlt]
    · simp [show ¬ (0 ≤ i ∧ i < (m : ℤ)) by omega, patch_of_mem (show i ∈ Λm by
        rw [hΛm, show i = (m : ℤ) by simp only [Set.mem_Icc, add_zero] at hiI; omega]; simp)]
/-- Repaired bound `rbRec v n k ≤ Real.sqrt (rhoAt seq m n k x y * rhoAt seq m n k y x)`. -/
theorem rbRec_le_sqrt_rhoAt_mul (seq : SpecSeq ℤ S)
    (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ)) {A : Set ℤ} (hA : A ⊆ Set.Iio (0 : ℤ))
    {v : ℕ → ℝ} (hv_mono : Monotone v) (hv_pos : ∀ k, 0 < v k)
    (hv_le : ∀ k i, v k ≤ ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
    (n : ℕ) : ∀ (m : ℕ) (k : ℤ), -1 ≤ k → k ≤ n → ∀ {x y : ℤ → S}, agreeOn A x y →
      rbRec v n k ≤ Real.sqrt (rhoAt seq m n k x y * rhoAt seq m n k y x) := by
  induction n with
  | zero =>
    intro m k hk1 hk2 x y hxy; by_cases hneg : k < 0
    · rw [rbRec_of_neg v 0 hneg, show k = -1 by omega, rhoAt_neg_one_mul_symm, Real.sqrt_one]
    · obtain rfl : k = 0 := by omega
      rw [show rbRec v 0 0 = v 0 by simp]; refine Real.le_sqrt_of_sq_le ?_; rw [sq]
      exact mul_le_mul (v_zero_le_rhoAt_zero seq hΛ hA hxy hv_le m)
        (v_zero_le_rhoAt_zero seq hΛ hA (agreeOn_symm hxy) hv_le m)
        (hv_pos 0).le (rhoAt_nonneg seq m 0 0 x y)
  | succ n ih =>
    intro m k hk1 hk2 x y hxy; by_cases hneg : k < 0
    · rw [rbRec_of_neg v (n + 1) hneg, show k = -1 by omega, rhoAt_neg_one_mul_symm, Real.sqrt_one]
    · lift k to ℕ using (not_lt.mp hneg); have hkn : k ≤ n + 1 := by exact_mod_cast hk2
      rw [rbRec_succ_nat v n k hkn]
      have hrb_xy := lem_rb1_at seq hΛ hA hxy hv_le m (n + 1) k (by omega) hkn
      have hrb_yx := lem_rb1_at seq hΛ hA (agreeOn_symm hxy) hv_le m (n + 1) k (by omega) hkn
      simp only [Nat.add_sub_cancel] at hrb_xy hrb_yx
      exact ((add_le_add (mul_le_mul_of_nonneg_left
          (ih (m + 1) ((k : ℤ) - 1) (by omega) (by omega) hxy) (hv_pos k).le)
        (Finset.sum_le_sum (s := Finset.Ico k (n + 1)) fun j hj ↦ mul_le_mul_of_nonneg_left
          (ih (m + 1) (j : ℤ) (by omega) (by have := (Finset.mem_Ico.mp hj).2; omega) hxy)
          (sub_nonneg.mpr (hv_mono (Nat.le_succ j))))).trans
        (weighted_sqrt_cs (Finset.Ico k (n + 1)) (hv_pos k).le (rhoAt_nonneg _ _ _ _ _ _)
          (rhoAt_nonneg _ _ _ _ _ _) (fun j _ ↦ sub_nonneg.mpr (hv_mono (Nat.le_succ j)))
          (fun j _ ↦ rhoAt_nonneg _ _ _ _ _ _) (fun j _ ↦ rhoAt_nonneg _ _ _ _ _ _))).trans
        (Real.sqrt_le_sqrt (mul_le_mul hrb_xy hrb_yx
          (add_nonneg (mul_nonneg (hv_pos k).le (rhoAt_nonneg _ _ _ _ _ _))
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hv_mono (Nat.le_succ j)))
              (rhoAt_nonneg _ _ _ _ _ _))) (rhoAt_nonneg _ _ _ _ _ _)))
/-- Squared form of `rbRec_le_sqrt_rhoAt_mul` at `k = 0`. -/
theorem rbRec_sq_le_rhoAt_mul (seq : SpecSeq ℤ S)
    (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ)) {A : Set ℤ} (hA : A ⊆ Set.Iio (0 : ℤ))
    {v : ℕ → ℝ} (hv_mono : Monotone v) (hv_pos : ∀ k, 0 < v k)
    (hv_le : ∀ k i, v k ≤ ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
    (m n : ℕ) {x y : ℤ → S} (hxy : agreeOn A x y) :
    (rbRec v n 0) ^ 2 ≤ rhoAt seq m n 0 x y * rhoAt seq m n 0 y x :=
  (pow_le_pow_left₀ (rbRec_nonneg hv_mono hv_pos n 0)
    (rbRec_le_sqrt_rhoAt_mul seq hΛ hA hv_mono hv_pos hv_le n m 0 (by omega) (by omega) hxy)
    2).trans_eq (Real.sq_sqrt (mul_nonneg (rhoAt_nonneg _ _ _ _ _ _) (rhoAt_nonneg _ _ _ _ _ _)))
omit [Fintype S] [Nonempty S] in
private lemma prop_rb_repaired_aux (seq : SpecSeq ℤ S) {A : Set ℤ} (a : ℕ → ℝ)
    (ha_nn : ∀ n, 0 ≤ a n)
    (ha_ge : ∀ (v : ℕ → ℝ), Monotone v → (∀ k, 0 < v k) →
      (∀ k i, v k ≤ ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i)) →
      ∀ n, (rbRec v n 0) ^ 2 ≤ a n) :
    let v : ℕ → ℝ := fun k ↦ sInf (Set.range fun i : ℕ ↦
      ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
    ∃ L : ℝ, Tendsto (fun n ↦ (rbPartialSum v n / (1 + rbPartialSum v n)) ^ 2) atTop (𝓝 L) ∧
      (L : EReal) ≤ Filter.liminf (fun n ↦ ((a n : ℝ) : EReal)) atTop := by
  intro v
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦
    Real.sInf_nonneg fun _ ⟨i, hi⟩ ↦ hi ▸ ratioInf_nonneg (seq.nonneg i)
  have hv_le : ∀ k i, v k ≤ ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i) :=
    fun k i ↦ csInf_le ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ ratioInf_nonneg (seq.nonneg j)⟩ ⟨i, rfl⟩
  have hv_mono : Monotone v := fun k₁ k₂ hk ↦ le_csInf ⟨_, 0, rfl⟩ fun _ ⟨i, hi⟩ ↦ hi ▸
    (hv_le k₁ i).trans (ratioInf_mono (seq.nonneg i)
      (Set.union_subset_union_right A (Set.Icc_subset_Icc le_rfl (by omega))))
  rcases (hv_nn 0).eq_or_lt with hv0 | hv0
  · refine ⟨0, by simp [show ∀ n, rbPartialSum v n = 0 from fun n ↦ Finset.sum_eq_zero fun k _ ↦
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) hv0.symm], ?_⟩
    have h0 : Filter.liminf (fun _ : ℕ ↦ (0 : EReal)) atTop = 0 := tendsto_const_nhds.liminf_eq
    rw [EReal.coe_zero, ← h0]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun n ↦
      by simpa using EReal.coe_le_coe_iff.mpr (ha_nn n))
  · have hv_pos : ∀ k, 0 < v k := fun k ↦ hv0.trans_le (hv_mono (Nat.zero_le k))
    obtain ⟨p₀, L₁, hp₀, hL₁, hL₁_le, _⟩ :=
      lem_rb2 hv_mono hv_pos fun k ↦ (hv_le k 0).trans (ratioInf_le_one (seq.pos 0))
    have hL₁_nn : 0 ≤ L₁ := ge_of_tendsto' hL₁ fun n ↦
      div_nonneg (rbPartialSum_nonneg hv_nn n) (by linarith [rbPartialSum_nonneg hv_nn n])
    have hsq := (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp (hp₀.pow 2)
    exact ⟨L₁ ^ 2, hL₁.pow 2, (EReal.coe_le_coe_iff.mpr (pow_le_pow_left₀ hL₁_nn hL₁_le 2)).trans
      (hsq.liminf_eq.symm.trans_le (Filter.liminf_le_liminf (Eventually.of_forall fun n ↦
        EReal.coe_le_coe_iff.mpr (ha_ge v hv_mono hv_pos hv_le n))))⟩
/-- Repaired liminf lower bound with $\inf_{m \ge 0}$ outside the symmetric product. -/
theorem prop_rb_repaired (seq : SpecSeq ℤ S) (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ))
    {A : Set ℤ} (hA : A ⊆ Set.Iio (0 : ℤ)) :
    let v : ℕ → ℝ := fun k ↦ sInf (Set.range fun i : ℕ ↦
      ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
    ∃ L : ℝ, Tendsto (fun n ↦ (rbPartialSum v n / (1 + rbPartialSum v n)) ^ 2) atTop (𝓝 L) ∧
      (L : EReal) ≤ Filter.liminf (fun n ↦
        ((sInf {r : ℝ | ∃ m : ℕ, ∃ x y, agreeOn A x y ∧
          r = rhoAt seq m n 0 x y * rhoAt seq m n 0 y x} : ℝ) : EReal)) atTop :=
  prop_rb_repaired_aux seq _ (fun _ ↦ Real.sInf_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦
      hr ▸ mul_nonneg (rhoAt_nonneg _ _ _ _ _ _) (rhoAt_nonneg _ _ _ _ _ _))
    fun _ hv_mono hv_pos hv_le n ↦ le_csInf
      ⟨_, 0, fun _ ↦ Classical.arbitrary S, fun _ ↦ Classical.arbitrary S, agreeOn_refl A _, rfl⟩
      fun _ ⟨m, _, _, hxy, hr⟩ ↦ hr ▸ rbRec_sq_le_rhoAt_mul seq hΛ hA hv_mono hv_pos hv_le m n hxy
/-- Repaired lower bound specialized to starting index `m = 0`. -/
theorem prop_rb_repaired_zero (seq : SpecSeq ℤ S) (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ))
    {A : Set ℤ} (hA : A ⊆ Set.Iio (0 : ℤ)) :
    let v : ℕ → ℝ := fun k ↦ sInf (Set.range fun i : ℕ ↦
      ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
    ∃ L : ℝ, Tendsto (fun n ↦ (rbPartialSum v n / (1 + rbPartialSum v n)) ^ 2) atTop (𝓝 L) ∧
      (L : EReal) ≤ Filter.liminf (fun n ↦
        ((sInf {r : ℝ | ∃ x y, agreeOn A x y ∧
          r = rhoAt seq 0 n 0 x y * rhoAt seq 0 n 0 y x} : ℝ) : EReal)) atTop :=
  prop_rb_repaired_aux seq _ (fun _ ↦ Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦
      hr ▸ mul_nonneg (rhoAt_nonneg _ _ _ _ _ _) (rhoAt_nonneg _ _ _ _ _ _))
    fun _ hv_mono hv_pos hv_le n ↦ le_csInf
      ⟨_, fun _ ↦ Classical.arbitrary S, fun _ ↦ Classical.arbitrary S, agreeOn_refl A _, rfl⟩
      fun _ ⟨_, _, hxy, hr⟩ ↦ hr ▸ rbRec_sq_le_rhoAt_mul seq hΛ hA hv_mono hv_pos hv_le 0 n hxy
end RepairedProp31

/-! ### Counterexample to line 893 and literal Proposition 3.1 -/

section Counterexample

private def ceWeight (m : ℕ) (x : ℤ → Bool) : ℝ :=
  if x (-1) = true then (if Even (Nat.log 2 (m + 1)) then 2 else 1)
  else (if Even (Nat.log 2 (m + 1)) then 1 else 2)
/-- Explicit continuous positive `[0, n]` specification sequence on $\mathrm{Bool}^{\mathbb{Z}}$. -/
def counterexampleSeq : SpecSeq ℤ Bool :=
  SpecSeq.ofNatInterval ceWeight
    (fun _ _ ↦ by dsimp only [ceWeight]; split_ifs <;> norm_num)
    (fun _ ↦ ⟨2, fun _ ↦ by dsimp only [ceWeight]; split_ifs <;> norm_num⟩)
    (measurable_const.ite (show MeasurableSet ((fun x : ℤ → Bool ↦ x (-1)) ⁻¹' {true}) from
      (measurable_pi_apply (-1)) (MeasurableSet.singleton true)) measurable_const)
    (fun n ↦ measurable_const.ite (show MeasurableSet[cylinderEvents
        ((Finset.Icc (0 : ℤ) (n : ℤ) : Set ℤ)ᶜ)] ((fun x : ℤ → Bool ↦ x (-1)) ⁻¹' {true}) from
      (measurable_cylinderEvent_apply (show (-1 : ℤ) ∈ _ by simp))
        (MeasurableSet.singleton true)) measurable_const)
/-- Volume evaluation of `counterexampleSeq`. -/
@[simp] theorem counterexampleSeq_Λ (n : ℕ) :
    counterexampleSeq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ) := SpecSeq.ofNatInterval_Λ _ _ _ _ _ n
private lemma counterexampleSeq_f (m : ℕ) : counterexampleSeq.f m = ceWeight m :=
  SpecSeq.ofNatInterval_f _ _ _ _ _ m
/-- `counterexampleSeq` is continuous on $\mathrm{Bool}^{\mathbb{Z}}$. -/
theorem counterexampleSeq_isContinuous : counterexampleSeq.IsContinuous :=
  (SpecSeq.isContinuous_iff _).mpr fun m ↦ by
    rw [counterexampleSeq_f]; refine continuous_iff_continuousAt.mpr fun x ↦
      ContinuousAt.congr (f := fun _ ↦ ceWeight m x) continuousAt_const ?_
    have hopen : IsOpen ((fun y : ℤ → Bool ↦ y (-1)) ⁻¹' {x (-1)}) :=
      (isOpen_discrete {x (-1)}).preimage (continuous_apply (-1))
    filter_upwards [hopen.mem_nhds rfl] with y hy; simp [ceWeight, show y (-1) = x (-1) from hy]
/-- Counterexample showing $\rho_{-1}^{(n)}(x,y)\rho_{-1}^{(n)}(y,x) < 1$ and failing the
literal global ratio lower bound with $\inf_m$ inside the product on `A = ∅`. -/
theorem line893_and_prop_rb_counterexample :
    let seq := counterexampleSeq
    let v : ℕ → ℝ := fun k ↦ sInf (Set.range fun i : ℕ ↦
      ratioInf ((∅ : Set ℤ) ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
    let x : ℤ → Bool := fun _ ↦ true
    let y : ℤ → Bool := fun _ ↦ false
    seq.IsContinuous ∧ (∀ k, v k = 1 / 2) ∧
    Tendsto (fun n ↦ (rbPartialSum v n / (1 + rbPartialSum v n)) ^ 2) atTop (𝓝 (1 / 4)) ∧
    (∀ n, rho seq n (-1) x y * rho seq n (-1) y x ≤ (1 / 4 : ℝ) ^ (n + 1) ∧
      rho seq n (-1) x y * rho seq n (-1) y x < 1) ∧
    (∀ n, rho seq n 0 x y * rho seq n 0 y x ≤ (1 / 4 : ℝ) ^ (n + 1)) ∧
    Filter.liminf (fun n ↦ ((sInf {r : ℝ | ∃ u w, agreeOn (∅ : Set ℤ) u w ∧
      r = rho seq n 0 u w * rho seq n 0 w u} : ℝ) : EReal)) atTop ≤ 0 ∧
    ((0 : ℝ) : EReal) < ((1 / 4 : ℝ) : EReal) := by
  intro seq v x y
  have hv_eq : ∀ k, v k = 1 / 2 := fun k ↦ by
    have hrat : ∀ i, ratioInf ((∅ : Set ℤ) ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i) =
        1 / 2 := fun i ↦ by
      have hfi : seq.f i = ceWeight i := counterexampleSeq_f i
      refine le_antisymm ?_ (le_ratioInf fun _ _ _ ↦ by
        rw [hfi]; dsimp only [ceWeight]; split_ifs <;> norm_num)
      let u₁ : ℤ → Bool := fun j ↦ decide (j ≠ -1); let u₂ : ℤ → Bool := fun _ ↦ true
      have hag12 : agreeOn ((∅ : Set ℤ) ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) u₁ u₂ :=
        agreeOn_iff.mpr fun j hj ↦ hj.elim False.elim fun h ↦ by
          have := (Set.mem_Icc.mp h).1; simp [u₁, u₂, show j ≠ -1 by omega]
      by_cases hev : Even (Nat.log 2 (i + 1))
      · exact (ratioInf_le_div (seq.nonneg i) hag12).trans_eq
          (by rw [hfi]; simp [ceWeight, u₁, u₂, hev])
      · exact (ratioInf_le_div (seq.nonneg i) (agreeOn_symm hag12)).trans_eq
          (by rw [hfi]; simp [ceWeight, u₁, u₂, hev])
    dsimp only [v]; simp_rw [hrat]; simp
  have htend :
      Tendsto (fun n ↦ (rbPartialSum v n / (1 + rbPartialSum v n)) ^ 2) atTop (𝓝 (1 / 4)) := by
    have hsum_val : ∀ n, rbPartialSum v n = 1 - (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
      induction n with
      | zero => simp [rbPartialSum_def, hv_eq]; norm_num
      | succ n ih =>
        rw [rbPartialSum_def, Finset.sum_range_succ, ← rbPartialSum_def, ih]; simp [hv_eq]; ring
    have hS : Tendsto (fun n ↦ rbPartialSum v n) atTop (𝓝 1) := by
      simp_rw [hsum_val]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1))
    convert (hS.div ((tendsto_const_nhds (x := (1 : ℝ))).add hS) (by norm_num)).pow 2 using 2
    norm_num
  have hbound : ∀ (n d : ℕ) (u w : ℤ → Bool),
      (∀ i ∈ Finset.Icc (2 ^ d - 1) (2 ^ d - 1 + n), ceWeight i u = 1 ∧ ceWeight i w = 2) →
      rho seq n (-1) u w ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n d u w huw ↦ by
    let m₀ := 2 ^ d - 1
    have hconst : ∀ z : ℤ → Bool, transferOp seq m₀ (m₀ + n) (fun _ ↦ 1) z =
        (∏ i ∈ Finset.Icc m₀ (m₀ + n), ceWeight i z) *
          sumOutside (Finset.Icc (m₀ : ℤ) ((m₀ + n : ℕ) : ℤ)) z (fun _ ↦ 1) := fun z ↦ by
      rw [transferOp_apply, ← sumOutside_mul_left, sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
      refine Finset.sum_congr rfl fun _ _ ↦ congrArg (· * 1) (Finset.prod_congr rfl fun i _ ↦ ?_)
      rw [show seq.f i = ceWeight i from counterexampleSeq_f i]; dsimp only [ceWeight]
      rw [patch_of_notMem (by simp only [Finset.mem_Icc]; omega)]
    exact (rho_le_rhoAt seq m₀ n (-1) u w).trans_eq (by
      rw [rhoAt_of_neg seq m₀ n (by norm_num), hconst u, hconst w, sumOutside_const,
        sumOutside_const, mul_div_mul_right _ _ (by positivity),
        Finset.prod_eq_one fun i hi ↦ (huw i hi).1,
        Finset.prod_congr rfl (g := fun _ ↦ (2 : ℝ)) fun i hi ↦ (huw i hi).2, Finset.prod_const,
        Nat.card_Icc, show m₀ + n + 1 - m₀ = n + 1 by omega, one_div, one_div, inv_pow])
  have hprod_neg1 : ∀ n : ℕ, rho seq n (-1) x y * rho seq n (-1) y x ≤ (1 / 4 : ℝ) ^ (n + 1) := by
    intro n
    have hlog : ∀ {d i : ℕ}, n < 2 ^ d → 2 ^ d - 1 ≤ i → i ≤ 2 ^ d - 1 + n →
        Nat.log 2 (i + 1) = d := fun {d i} hd h1 h2 ↦ by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr
          (by rw [pow_succ]; omega)))
        ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega))
    have h1 := hbound n (2 * n + 1) x y fun i hi ↦ by
      have : ¬ Even (Nat.log 2 (i + 1)) := by
        rw [hlog (lt_trans (by omega) Nat.lt_two_pow_self) (Finset.mem_Icc.mp hi).1
          (Finset.mem_Icc.mp hi).2, Nat.not_even_iff_odd]; exact ⟨n, by ring⟩
      simp [ceWeight, x, y, this]
    have h2 := hbound n (2 * n + 2) y x fun i hi ↦ by
      have : Even (Nat.log 2 (i + 1)) := by
        rw [hlog (lt_trans (by omega) Nat.lt_two_pow_self) (Finset.mem_Icc.mp hi).1
          (Finset.mem_Icc.mp hi).2]; exact ⟨n + 1, by ring⟩
      simp [ceWeight, x, y, this]
    exact (mul_le_mul h1 h2 (rho_nonneg seq n (-1) y x) (by positivity)).trans_eq
      (by rw [← mul_pow]; norm_num)
  have hrho0_le : ∀ (n : ℕ) (u w : ℤ → Bool), rho seq n 0 u w ≤ rho seq n (-1) u w := fun n u w ↦ by
    rw [rho_def, rho_def]; refine le_csInf ⟨_, 0, rfl⟩ ?_; rintro _ ⟨m, rfl⟩
    exact (rho_le_rhoAt seq m n 0 u w).trans (rhoAt_zero_le_neg_one seq m n u w)
  have hprod_0 : ∀ n : ℕ, rho seq n 0 x y * rho seq n 0 y x ≤ (1 / 4 : ℝ) ^ (n + 1) := fun n ↦
    (mul_le_mul (hrho0_le n x y) (hrho0_le n y x) (rho_nonneg seq n 0 y x)
      (rho_nonneg seq n (-1) x y)).trans (hprod_neg1 n)
  have hliminf : Filter.liminf (fun n ↦ ((sInf {r : ℝ | ∃ u w, agreeOn (∅ : Set ℤ) u w ∧
      r = rho seq n 0 u w * rho seq n 0 w u} : ℝ) : EReal)) atTop ≤ 0 := by
    have hpow0 :
        Tendsto (fun n : ℕ ↦ (((1 / 4 : ℝ) ^ (n + 1) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
      simpa [Function.comp_def, EReal.coe_zero] using
        (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
            (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1))
    rw [← hpow0.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr ?_)
    refine le_trans (csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦
      hr ▸ mul_nonneg (rho_nonneg _ _ _ _ _) (rho_nonneg _ _ _ _ _)⟩
      ⟨x, y, agreeOn_empty x y, rfl⟩) (hprod_0 n)
  exact ⟨counterexampleSeq_isContinuous, hv_eq, htend, fun n ↦ ⟨hprod_neg1 n,
    (hprod_neg1 n).trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))⟩,
    hprod_0, hliminf, EReal.coe_lt_coe_iff.mpr (by norm_num)⟩
end Counterexample

end Papers.arxiv_2504_15750
