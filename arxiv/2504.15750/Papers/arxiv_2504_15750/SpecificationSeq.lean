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

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Specification Sequences and Potential Tail Variations

Specification sequences from positive specifications, shift-invariant $[0, n]$ specification
sequences and ratio variation bounds, unique specification reconstruction from an exhausting
specification sequence, interaction potential specification sequences with tail variation bounds,
and counterexamples to two compiled-source discrepancies (`main.tex`,
Section 2, lines 566–631).

- `\eqref{eq:fbar}`: `SpecSeq.ofSpec`, `ofSpec_prod`, `ofSpec_isFor`, `ofSpec_isContinuous`.
- `\eqref{eq:fs}`, `\eqref{eq:f+var}`: `SpecSeq.ofShiftSpec`, `ofShiftSpec_ratioSup_*_le`, and
  erratum counterexample `line600_fplusvar_strict_lt` (line 600 equality is in general $\le$).
- Converse: `Specification.ofSpecSeq`, `ofSpecSeq_isFor`, `ofSpecSeq_unique`.
- `\eqref{eq:ipf+}`, `\eqref{eq:ipr}`: `SpecSeq.ofPotential`, `ofPotential_isFor`,
  `InteractionPotential.{rightTailVar,leftTailVar}`, `ofPotential_log_ratioSup_{Iic,Ici}_le`,
  `ofPotential_ipr_of_{reflection,pair}`, and erratum counterexample `line627_ipr_counterexample`
  (asymmetric 3-body potentials require `leftTailVar` rather than `rightTailVar`).
-/

public section

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology
open scoped ENNReal Topology

/-! ### Constructing a specification sequence from a positive specification -/

section OfSpec

/-- A positive continuous specification weight on a nonempty volume is bounded away from zero on
a finite product space. -/
theorem Specification.exists_pos_lowerBound_of_isContinuous {I S : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [MeasurableSpace S] (V : Specification I S)
    (hpos : V.IsPositive) (hcont : V.IsContinuous) {Λ : Finset I} (hΛ : Λ.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : I → S, c ≤ V.phi Λ x := by
  have : CompactSpace S := Finite.compactSpace
  obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    ((Specification.isContinuous_iff V).mp hcont Λ hΛ).continuousOn
  exact ⟨V.phi Λ xmin, (Specification.isPositive_iff V).mp hpos Λ xmin hΛ,
    fun x ↦ hmin (Set.mem_univ x)⟩

private lemma patch_insert_eq_patch_singleton {I S : Type*} [DecidableEq I] {Λ : Finset I} {j : I}
    (x xStar : I → S) :
    patch (insert j Λ) x ((insert j Λ).restrict xStar) =
      patch {j} (patch Λ x (Λ.restrict xStar)) (({j} : Finset I).restrict xStar) := by
  ext k; by_cases hkj : k = j
  · subst hkj; simp [Finset.restrict_def]
  · by_cases hkΛ : k ∈ Λ <;> simp [hkj, hkΛ, Finset.restrict_def]

namespace SpecSeq
section DefOfSpec
variable {I S : Type*} [Fintype S] [MeasurableSpace S] [DecidableEq I]
  (V : Specification I S) (hpos : V.IsPositive) (i : ℕ → I) (Λ : ℕ → Finset I)
  (hΛ₀ : Λ 0 = {i 0}) (hΛ_notMem : ∀ n, i (n + 1) ∉ Λ n)
  (hΛ_succ : ∀ n, Λ (n + 1) = insert (i (n + 1)) (Λ n))
  (hlow : ∀ n, ∃ c : ℝ, 0 < c ∧ ∀ x : I → S, c ≤ V.phi {i n} x) (xStar : I → S)

/-- Specification sequence constructed from a positive specification `V`, an expanding single-site
volume sequence `Λ` with new sites `i`, positive lower bounds `hlow`, and reference `xStar`. -/
noncomputable def ofSpec : SpecSeq I S where
  Λ := Λ
  f
    | 0 => fun x ↦ V.phi {i 0} x / V.phi {i 0} (patch (Λ 0) x ((Λ 0).restrict xStar))
    | n + 1 => fun x ↦ V.phi {i (n + 1)} (patch (Λ n) x ((Λ n).restrict xStar)) /
        V.phi {i (n + 1)} (patch (Λ (n + 1)) x ((Λ (n + 1)).restrict xStar))
  exists_singleton_zero := ⟨i 0, fun k ↦ by simp [hΛ₀]⟩
  exists_insert_succ n := ⟨i (n + 1), hΛ_notMem n, fun k ↦ by simp [hΛ_succ n]⟩
  pos n x := by
    cases n <;> exact div_pos ((Specification.isPositive_iff V).mp hpos _ _
      (Finset.singleton_nonempty _)) ((Specification.isPositive_iff V).mp hpos _ _
      (Finset.singleton_nonempty _))
  bdd n := by
    obtain ⟨c, hc, hcle⟩ := hlow n; refine ⟨1 / c, fun x ↦ ?_⟩
    cases n <;>
    · rw [abs_of_pos (div_pos ((Specification.isPositive_iff V).mp hpos _ _
        (Finset.singleton_nonempty _)) ((Specification.isPositive_iff V).mp hpos _ _
        (Finset.singleton_nonempty _)))]
      exact div_le_div₀ zero_le_one (V.phi_le_one (Finset.singleton_nonempty _) _) hc (hcle _)
  measurable_zero := (V.measurable {i 0}).div ((V.measurable {i 0}).comp (measurable_patch (Λ 0) _))
  measurable_succ n := by
    have hsub : ((Λ (n + 1) : Set I)ᶜ) ⊆ ((Λ n : Set I)ᶜ) := Set.compl_subset_compl.mpr fun k hk ↦
      by rw [Finset.mem_coe, hΛ_succ n]; exact Finset.mem_insert_of_mem hk
    exact ((V.measurable {i (n + 1)}).comp (measurable_patch_cylinderEvents_compl (Λ n) _)).div
      (((V.measurable {i (n + 1)}).comp
        (measurable_patch_cylinderEvents_compl (Λ (n + 1)) _)).mono
          (cylinderEvents_mono hsub) le_rfl)

/-- Volume sequence of `SpecSeq.ofSpec`. -/
@[simp] theorem ofSpec_Λ (n : ℕ) :
    (ofSpec V hpos i Λ hΛ₀ hΛ_notMem hΛ_succ hlow xStar).Λ n = Λ n := by rfl
/-- Zero-th weight function of `SpecSeq.ofSpec`. -/
@[simp] theorem ofSpec_f_zero (x : I → S) :
    (ofSpec V hpos i Λ hΛ₀ hΛ_notMem hΛ_succ hlow xStar).f 0 x =
      V.phi {i 0} x / V.phi {i 0} (patch (Λ 0) x ((Λ 0).restrict xStar)) := by rfl
/-- Successor weight function of `SpecSeq.ofSpec`. -/
@[simp] theorem ofSpec_f_succ (n : ℕ) (x : I → S) :
    (ofSpec V hpos i Λ hΛ₀ hΛ_notMem hΛ_succ hlow xStar).f (n + 1) x =
      V.phi {i (n + 1)} (patch (Λ n) x ((Λ n).restrict xStar)) /
        V.phi {i (n + 1)} (patch (Λ (n + 1)) x ((Λ (n + 1)).restrict xStar)) := by rfl
/-- Telescoping product formula for `SpecSeq.ofSpec`. -/
theorem ofSpec_prod (n : ℕ) (x : I → S) :
    (∏ j ∈ Finset.range (n + 1), (ofSpec V hpos i Λ hΛ₀ hΛ_notMem hΛ_succ hlow xStar).f j x) =
      V.phi (Λ n) x / V.phi (Λ n) (patch (Λ n) x ((Λ n).restrict xStar)) := by
  let seq := ofSpec V hpos i Λ hΛ₀ hΛ_notMem hΛ_succ hlow xStar
  induction n with
  | zero => rw [Finset.prod_range_one]; simp only [ofSpec_f_zero, hΛ₀]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hsing : {i (n + 1)} ⊆ Λ (n + 1) := by
      rw [hΛ_succ n]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have hne : (Λ n).Nonempty := seq.nonempty n; have hsub : Λ n ⊆ Λ (n + 1) := seq.subset_succ n
    have h1 := V.phi_div_patch_eq hpos hne hsub x ((Λ n).restrict xStar)
    have h2 : seq.f (n + 1) x = V.phi (Λ (n + 1)) (patch (Λ n) x ((Λ n).restrict xStar)) /
        V.phi (Λ (n + 1)) (patch (Λ (n + 1)) x ((Λ (n + 1)).restrict xStar)) := by
      rw [ofSpec_f_succ, show patch (Λ (n + 1)) x ((Λ (n + 1)).restrict xStar) =
        patch {i (n + 1)} (patch (Λ n) x ((Λ n).restrict xStar))
          (({i (n + 1)} : Finset I).restrict xStar) by
        rw [hΛ_succ n]; exact patch_insert_eq_patch_singleton x xStar]
      exact V.phi_div_patch_eq hpos (Finset.singleton_nonempty _) hsing _ _
    rw [h1, h2, div_mul_div_cancel₀
      ((Specification.isPositive_iff V).mp hpos (Λ (n + 1)) _ (hne.mono hsub)).ne']
/-- `SpecSeq.ofSpec` is a specification sequence for `V`. -/
theorem ofSpec_isFor : (ofSpec V hpos i Λ hΛ₀ hΛ_notMem hΛ_succ hlow xStar).IsFor V := by
  let seq := ofSpec V hpos i Λ hΛ₀ hΛ_notMem hΛ_succ hlow xStar
  rw [isFor_iff]; intro n x
  have hne : (Λ n).Nonempty := seq.nonempty n
  have hprod := ofSpec_prod V hpos i Λ hΛ₀ hΛ_notMem hΛ_succ hlow xStar n
  have hsum : sumOutside (Λ n) x (fun y ↦ ∏ j ∈ Finset.range (n + 1), seq.f j y) =
      (V.phi (Λ n) (patch (Λ n) x ((Λ n).restrict xStar)))⁻¹ := by
    rw [sumOutside_eq_sum_patch,
      Finset.sum_congr rfl fun ζ _ ↦ by rw [hprod, patch_self, div_eq_mul_inv],
      ← Finset.sum_mul, ← sumOutside_eq_sum_patch, V.sum_eq_one (Λ n) x hne, one_mul]
  rw [ofSpec_Λ, hprod x, hsum, div_eq_mul_inv, inv_inv]
  exact (div_mul_cancel₀ _ ((Specification.isPositive_iff V).mp hpos (Λ n) _ hne).ne').symm
/-- Continuity of `SpecSeq.ofSpec` when `V` is continuous. -/
theorem ofSpec_isContinuous [TopologicalSpace S] (hcont : V.IsContinuous) :
    (ofSpec V hpos i Λ hΛ₀ hΛ_notMem hΛ_succ hlow xStar).IsContinuous := by
  rw [isContinuous_iff]; intro n
  have hp : ∀ m x, V.phi {i m} x ≠ 0 := fun m x ↦
    ((Specification.isPositive_iff V).mp hpos _ x (Finset.singleton_nonempty _)).ne'
  cases n with
  | zero =>
    have hc := (Specification.isContinuous_iff V).mp hcont {i 0} (Finset.singleton_nonempty _)
    exact hc.div (hc.comp (continuous_patch (Λ 0) _)) fun _ ↦ hp 0 _
  | succ n =>
    have hc := (Specification.isContinuous_iff V).mp hcont {i (n + 1)} (Finset.singleton_nonempty _)
    exact (hc.comp (continuous_patch (Λ n) _)).div (hc.comp (continuous_patch (Λ (n + 1)) _))
      fun _ ↦ hp (n + 1) _

end DefOfSpec
end SpecSeq
end OfSpec

/-! ### Shift-invariant `[0, n]` specification sequence and ratio variation bounds -/

section ShiftSpec

private lemma agreeOn_shift_patch_of_agreeOn {S : Type*} {s : S} {j : ℕ} {A B : Set ℤ}
    (hmap : ∀ k ∈ B, (j : ℤ) + k ∈ A) {x y : ℤ → S} (hxy : agreeOn A x y) :
    agreeOn B (shift (j : ℤ) (patch (Finset.Ico (0 : ℤ) (j : ℤ)) x (fun _ ↦ s)))
      (shift (j : ℤ) (patch (Finset.Ico (0 : ℤ) (j : ℤ)) y (fun _ ↦ s))) :=
  agreeOn_iff.mpr fun k hk ↦ by
    simp only [shift_apply]
    by_cases hmem : (j : ℤ) + k ∈ Finset.Ico (0 : ℤ) (j : ℤ)
    · rw [patch_of_mem hmem, patch_of_mem hmem]
    · rw [patch_of_notMem hmem, patch_of_notMem hmem]
      exact agreeOn_iff.mp hxy ((j : ℤ) + k) (hmap k hk)

namespace SpecSeq
section DefShiftSpec
variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [MeasurableSpace S]

/-- Shift-invariant `[0, n]` specification sequence associated with a positive continuous
shift-invariant specification `V` on `ℤ → S` and a reference spin `s : S`. -/
noncomputable def ofShiftSpec (V : Specification ℤ S) (hpos : V.IsPositive) (hcont : V.IsContinuous)
    (_hshift : V.IsShiftInvariant) (s : S) : SpecSeq ℤ S :=
  ofSpec V hpos (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ Finset.Icc (0 : ℤ) (n : ℤ))
    (by ext k; simp) (fun n ↦ by simp) (fun n ↦ by ext k; simp; omega)
    (fun n ↦ V.exists_pos_lowerBound_of_isContinuous hpos hcont (Finset.singleton_nonempty _))
    (fun _ ↦ s)

variable (V : Specification ℤ S) (hpos : V.IsPositive) (hcont : V.IsContinuous)
  (hshift : V.IsShiftInvariant) (s : S)

/-- Volumes of `SpecSeq.ofShiftSpec` are `[0, n]`. -/
@[simp] theorem ofShiftSpec_Λ (n : ℕ) :
    (ofShiftSpec V hpos hcont hshift s).Λ n = Finset.Icc (0 : ℤ) (n : ℤ) := by rfl
/-- `SpecSeq.ofShiftSpec` is a specification sequence for `V`. -/
theorem ofShiftSpec_isFor : (ofShiftSpec V hpos hcont hshift s).IsFor V := ofSpec_isFor ..
/-- `SpecSeq.ofShiftSpec` is continuous. -/
theorem ofShiftSpec_isContinuous : (ofShiftSpec V hpos hcont hshift s).IsContinuous :=
  ofSpec_isContinuous V hpos _ _ _ _ _ _ _ hcont
/-- The initial weight `f_0` of `SpecSeq.ofShiftSpec` equals `φ_{0}(x) / φ_{0}(s_0 x)`. -/
theorem ofShiftSpec_f_zero :
    (ofShiftSpec V hpos hcont hshift s).f 0 =
      fun x ↦ V.phi {0} x / V.phi {0} (updateCoord x 0 s) := by
  funext x; refine congrArg (fun z ↦ V.phi {0} x / V.phi {0} z) (funext fun k ↦ ?_)
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Finset.restrict_def]
  · simp [hk, updateCoord_of_ne hk]
/-- Shifted-patch representation of `f_j` for `SpecSeq.ofShiftSpec`. -/
theorem ofShiftSpec_f_eq (j : ℕ) (x : ℤ → S) :
    (ofShiftSpec V hpos hcont hshift s).f j x =
      (ofShiftSpec V hpos hcont hshift s).f 0
        (shift (j : ℤ) (patch (Finset.Ico (0 : ℤ) (j : ℤ)) x (fun _ ↦ s))) := by
  rw [ofShiftSpec_f_zero]
  have hphi : ∀ (m : ℤ) (z : ℤ → S), V.phi {m} z = V.phi {0} (shift m z) := fun m z ↦ by
    rw [show ({m} : Finset ℤ) = ({0} : Finset ℤ).map (Equiv.addLeft m).toEmbedding by ext k; simp]
    exact (Specification.isShiftInvariant_iff V).mp hshift m {0} z (Finset.singleton_nonempty 0)
  cases j with
  | zero =>
    rw [show shift ((0 : ℕ) : ℤ) (patch (Finset.Ico (0 : ℤ) ((0 : ℕ) : ℤ)) x (fun _ ↦ s)) = x by
      ext k; simp [shift_apply], ← ofShiftSpec_f_zero V hpos hcont hshift s]
  | succ m =>
    let z := patch (Finset.Ico (0 : ℤ) ((m + 1 : ℕ) : ℤ)) x (fun _ ↦ s)
    have hIco : Finset.Ico (0 : ℤ) ((m + 1 : ℕ) : ℤ) = Finset.Icc (0 : ℤ) (m : ℤ) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.cast_succ]; omega
    have hz1 : patch (Finset.Icc (0 : ℤ) (m : ℤ)) x
        ((Finset.Icc (0 : ℤ) (m : ℤ)).restrict (fun _ ↦ s)) = z := by
      ext k; dsimp only [z]; by_cases hk : k ∈ Finset.Icc (0 : ℤ) (m : ℤ)
      · rw [patch_of_mem hk, patch_of_mem (hIco ▸ hk)]; rfl
      · rw [patch_of_notMem hk, patch_of_notMem (hIco ▸ hk)]
    have hz2 : shift ((m + 1 : ℕ) : ℤ) (patch (Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ)) x
          ((Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ)).restrict (fun _ ↦ s))) =
        updateCoord (shift ((m + 1 : ℕ) : ℤ) z) 0 s := by
      ext k; rcases eq_or_ne k 0 with rfl | hk
      · simp only [shift_apply, add_zero]
        rw [patch_of_mem (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, le_rfl⟩), updateCoord_same]; rfl
      · simp only [shift_apply, updateCoord_of_ne hk]
        have hiff : ((m + 1 : ℕ) : ℤ) + k ∈ Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ) ↔
            ((m + 1 : ℕ) : ℤ) + k ∈ Finset.Ico (0 : ℤ) ((m + 1 : ℕ) : ℤ) := by
          simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        by_cases hmem : ((m + 1 : ℕ) : ℤ) + k ∈ Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ)
        · dsimp only [z]; rw [patch_of_mem hmem, patch_of_mem (hiff.mp hmem)]; rfl
        · dsimp only [z]; rw [patch_of_notMem hmem, patch_of_notMem (hiff.not.mp hmem)]
    change V.phi {((m + 1 : ℕ) : ℤ)} (patch (Finset.Icc (0 : ℤ) (m : ℤ)) x
        ((Finset.Icc (0 : ℤ) (m : ℤ)).restrict (fun _ ↦ s))) /
      V.phi {((m + 1 : ℕ) : ℤ)} (patch (Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ)) x
        ((Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ)).restrict (fun _ ↦ s))) = _
    rw [hphi ((m + 1 : ℕ) : ℤ), hphi ((m + 1 : ℕ) : ℤ), hz1, hz2]

private lemma eratioSup_ofShiftSpec_le (j : ℕ) {A B : Set ℤ} (hmap : ∀ k ∈ B, (j : ℤ) + k ∈ A) :
    eratioSup A ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      eratioSup B ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  eratioSup_le fun x y hxy ↦ by
    rw [ofShiftSpec_f_eq V hpos hcont hshift s j x, ofShiftSpec_f_eq V hpos hcont hshift s j y]
    exact ofReal_div_le_eratioSup (agreeOn_shift_patch_of_agreeOn hmap hxy)
private lemma eratioSup_ofShiftSpec_f_zero_ne_top (B : Set ℤ) :
    eratioSup B ((ofShiftSpec V hpos hcont hshift s).f 0) ≠ ⊤ := by
  have : CompactSpace S := Finite.compactSpace
  exact eratioSup_ne_top_of_continuous B ((ofShiftSpec V hpos hcont hshift s).pos 0)
    ((isContinuous_iff _).mp (ofShiftSpec_isContinuous V hpos hcont hshift s) 0)
private lemma ratioSup_ofShiftSpec_le (j : ℕ) {A B : Set ℤ}
    (hle : eratioSup A ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      eratioSup B ((ofShiftSpec V hpos hcont hshift s).f 0)) :
    ratioSup A ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      ratioSup B ((ofShiftSpec V hpos hcont hshift s).f 0) := by
  rw [ratioSup_def, ratioSup_def]
  exact ENNReal.toReal_mono (eratioSup_ofShiftSpec_f_zero_ne_top V hpos hcont hshift s B) hle

/-- Extended-real interval ratio bound for `SpecSeq.ofShiftSpec`. -/
theorem ofShiftSpec_eratioSup_Icc_le (i j n : ℕ) :
    eratioSup (Set.Icc (-(n : ℤ)) (i + j : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      eratioSup (Set.Icc (-(n : ℤ) - j) (i : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  eratioSup_ofShiftSpec_le V hpos hcont hshift s j fun _ hk ↦ by simp only [mem_Icc] at hk ⊢; omega
/-- Real interval ratio bound `r_{[-n, i+j]}(f_j) ≤ r_{[-n-j, i]}(f_0)` for `ofShiftSpec`. -/
theorem ofShiftSpec_ratioSup_Icc_le (i j n : ℕ) :
    ratioSup (Set.Icc (-(n : ℤ)) (i + j : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      ratioSup (Set.Icc (-(n : ℤ) - j) (i : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  ratioSup_ofShiftSpec_le V hpos hcont hshift s j (ofShiftSpec_eratioSup_Icc_le ..)
/-- Real interval ratio bound `r_{[-n, i+j]}(f_j) ≤ r_{[-n, i]}(f_0)` for `ofShiftSpec`. -/
theorem ofShiftSpec_ratioSup_Icc_le_base (i j n : ℕ) :
    ratioSup (Set.Icc (-(n : ℤ)) (i + j : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      ratioSup (Set.Icc (-(n : ℤ)) (i : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  (ofShiftSpec_ratioSup_Icc_le V hpos hcont hshift s i j n).trans
    (ratioSup_mono_of_ne_top (fun _ hk ↦ by simp only [Set.mem_Icc] at hk ⊢; omega)
      (eratioSup_ofShiftSpec_f_zero_ne_top V hpos hcont hshift s _))
/-- Extended-real left-ray ratio bound `r_{(-∞, i+j]}(f_j) ≤ r_{(-∞, i]}(f_0)`. -/
theorem ofShiftSpec_eratioSup_Iic_le (i j : ℕ) :
    eratioSup (Set.Iic (i + j : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      eratioSup (Set.Iic (i : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  eratioSup_ofShiftSpec_le V hpos hcont hshift s j fun _ hk ↦ by simp only [mem_Iic] at hk ⊢; omega
/-- Real left-ray ratio bound `r_{(-∞, i+j]}(f_j) ≤ r_{(-∞, i]}(f_0)`. -/
theorem ofShiftSpec_ratioSup_Iic_le (i j : ℕ) :
    ratioSup (Set.Iic (i + j : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      ratioSup (Set.Iic (i : ℤ)) ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  ratioSup_ofShiftSpec_le V hpos hcont hshift s j (ofShiftSpec_eratioSup_Iic_le ..)
/-- Extended-real right-ray ratio bound `r_{[-i, ∞)}(f_j) ≤ r_{[-i-j, ∞)}(f_0)`. -/
theorem ofShiftSpec_eratioSup_Ici_le_shift (i j : ℕ) :
    eratioSup (Set.Ici (-(i : ℤ))) ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      eratioSup (Set.Ici (-(i : ℤ) - j)) ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  eratioSup_ofShiftSpec_le V hpos hcont hshift s j fun _ hk ↦ by simp only [mem_Ici] at hk ⊢; omega
/-- Extended-real right-ray ratio bound `r_{[-i, ∞)}(f_j) ≤ r_{[-i, ∞)}(f_0)`. -/
theorem ofShiftSpec_eratioSup_Ici_le (i j : ℕ) :
    eratioSup (Set.Ici (-(i : ℤ))) ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      eratioSup (Set.Ici (-(i : ℤ))) ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  (ofShiftSpec_eratioSup_Ici_le_shift V hpos hcont hshift s i j).trans
    (eratioSup_mono fun _ hk ↦ by simp only [Set.mem_Ici] at hk ⊢; omega)
/-- Real right-ray ratio bound `r_{[-i, ∞)}(f_j) ≤ r_{[-i-j, ∞)}(f_0)`. -/
theorem ofShiftSpec_ratioSup_Ici_le_shift (i j : ℕ) :
    ratioSup (Set.Ici (-(i : ℤ))) ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      ratioSup (Set.Ici (-(i : ℤ) - j)) ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  ratioSup_ofShiftSpec_le V hpos hcont hshift s j (ofShiftSpec_eratioSup_Ici_le_shift ..)
/-- Real right-ray ratio bound `r_{[-i, ∞)}(f_j) ≤ r_{[-i, ∞)}(f_0)`. -/
theorem ofShiftSpec_ratioSup_Ici_le (i j : ℕ) :
    ratioSup (Set.Ici (-(i : ℤ))) ((ofShiftSpec V hpos hcont hshift s).f j) ≤
      ratioSup (Set.Ici (-(i : ℤ))) ((ofShiftSpec V hpos hcont hshift s).f 0) :=
  ratioSup_ofShiftSpec_le V hpos hcont hshift s j (ofShiftSpec_eratioSup_Ici_le ..)
end DefShiftSpec
end SpecSeq

/-! ### Shared finite-range shift-invariant pattern potential helper -/

private lemma min'_map_addLeft (i : ℤ) {Λ : Finset ℤ} (hΛ : Λ.Nonempty) :
    (Λ.map (Equiv.addLeft i).toEmbedding).min' hΛ.map = i + Λ.min' hΛ :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_map.mpr ⟨Λ.min' hΛ, Finset.min'_mem Λ hΛ, rfl⟩))
    (Finset.le_min' _ _ _ fun _ ha ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact Int.add_le_add_left (Finset.min'_le Λ b hb) i)
private lemma map_addLeft_inj {B : Finset ℤ} (hB : B.Nonempty) {d₁ d₂ : ℤ}
    (h : B.map (Equiv.addLeft d₁).toEmbedding = B.map (Equiv.addLeft d₂).toEmbedding) :
    d₁ = d₂ := by
  have h1 := min'_map_addLeft d₁ hB; have h2 := min'_map_addLeft d₂ hB
  have hm : (B.map (Equiv.addLeft d₁).toEmbedding).min' hB.map =
      (B.map (Equiv.addLeft d₂).toEmbedding).min' hB.map := by congr 1
  omega

section PatternPotential
variable (B : Finset ℤ) (hB : B.Nonempty) (g : (ℤ → Bool) → ℝ)
  (hg : Measurable[cylinderEvents (B : Set ℤ)] g)

private def patternPotential : InteractionPotential ℤ Bool where
  val Λ x :=
    if h : Λ.Nonempty then
      if Λ = B.map (Equiv.addLeft (Λ.min' h - B.min' hB)).toEmbedding then
        g (shift (Λ.min' h - B.min' hB) x)
      else 0
    else 0
  measurable Λ := by
    by_cases h : Λ.Nonempty
    · set d : ℤ := Λ.min' h - B.min' hB
      by_cases hEq : Λ = B.map (Equiv.addLeft d).toEmbedding
      · suffices Measurable[cylinderEvents (Λ : Set ℤ)] (fun x ↦ g (shift d x)) by
          convert this using 1; ext x; split_ifs; rfl
        exact hg.comp (measurable_cylinderEvents_iff.mpr fun k hk ↦
          measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ Bool)
            (by rw [Finset.mem_coe, hEq]; exact Finset.mem_map.mpr ⟨k, hk, rfl⟩))
      · convert measurable_const (a := (0 : ℝ)) using 1; ext x; split_ifs; rfl
    · convert measurable_const (a := (0 : ℝ)) using 1; ext x; split_ifs; rfl
private lemma patternPotential_val_translate (d : ℤ) (x : ℤ → Bool) :
    (patternPotential B hB g hg).val (B.map (Equiv.addLeft d).toEmbedding) x = g (shift d x) := by
  have hne : (B.map (Equiv.addLeft d).toEmbedding).Nonempty := hB.map
  have hmin : (B.map (Equiv.addLeft d).toEmbedding).min' hne - B.min' hB = d := by
    rw [min'_map_addLeft d hB]; ring
  dsimp only [patternPotential]; simp only [hne, ↓reduceDIte, hmin, ↓reduceIte]
private lemma patternPotential_val_eq_zero {Λ : Finset ℤ}
    (hnot : ∀ d : ℤ, Λ ≠ B.map (Equiv.addLeft d).toEmbedding) (x : ℤ → Bool) :
    (patternPotential B hB g hg).val Λ x = 0 := by
  dsimp only [patternPotential]; split_ifs with h hEq <;> [exact (hnot _ hEq).elim; rfl; rfl]
private lemma patternPotential_isShiftInvariant :
    (patternPotential B hB g hg).IsShiftInvariant := by
  rw [InteractionPotential.isShiftInvariant_iff]; intro i Λ x hΛ
  have hcomp : ∀ d : ℤ, B.map (Equiv.addLeft (i + d)).toEmbedding =
      (B.map (Equiv.addLeft d).toEmbedding).map (Equiv.addLeft i).toEmbedding := fun d ↦ by
    ext k; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨d + b, ⟨b, hb, rfl⟩, by dsimp at h ⊢; omega⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨b, hb, by dsimp at h ⊢; omega⟩⟩
  by_cases hEq : Λ = B.map (Equiv.addLeft (Λ.min' hΛ - B.min' hB)).toEmbedding
  · rw [show Λ.map (Equiv.addLeft i).toEmbedding =
        B.map (Equiv.addLeft (i + (Λ.min' hΛ - B.min' hB))).toEmbedding by rw [hcomp, ← hEq],
      patternPotential_val_translate]
    conv_rhs => rw [hEq, patternPotential_val_translate]
    congr 1; ext k; simp [shift_apply, add_assoc]
  · have hnot1 : ∀ d : ℤ, Λ ≠ B.map (Equiv.addLeft d).toEmbedding := fun d hd ↦
      hEq ((show Λ.min' hΛ - B.min' hB = d by subst hd; rw [min'_map_addLeft d hB]; ring).symm ▸ hd)
    have hnot2 : ∀ d : ℤ, Λ.map (Equiv.addLeft i).toEmbedding ≠
        B.map (Equiv.addLeft d).toEmbedding := fun d hd ↦ hnot1 (d - i) <| by
      rw [show d = i + (d - i) by ring, hcomp] at hd; exact Finset.map_injective _ hd
    rw [patternPotential_val_eq_zero B hB g hg hnot2,
      patternPotential_val_eq_zero B hB g hg hnot1]
private lemma patternPotential_isSummable : (patternPotential B hB g hg).IsSummablePotential := by
  rw [InteractionPotential.isSummablePotential_iff]; intro a
  let S : Finset {Λ : Finset ℤ // a ∈ Λ} := B.attach.image fun b ↦
    ⟨B.map (Equiv.addLeft (a - b.1)).toEmbedding, Finset.mem_map.mpr ⟨b.1, b.2, by dsimp; ring⟩⟩
  refine summable_of_ne_finset_zero (s := S) fun Λ hΛ ↦ ?_
  have hnot : ∀ d : ℤ, Λ.1 ≠ B.map (Equiv.addLeft d).toEmbedding := fun d hd ↦ by
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp (hd ▸ Λ.2)
    have hdb : d = a - b := by dsimp at hab; omega
    exact hΛ (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, Subtype.ext (hdb ▸ hd).symm⟩)
  exact le_antisymm ((patternPotential B hB g hg).potNorm_le_of_forall le_rfl fun x ↦ by
    rw [patternPotential_val_eq_zero B hB g hg hnot x, abs_zero])
    ((patternPotential B hB g hg).potNorm_nonneg Λ.1)
private lemma patternPotential_tsum_zero (P : Finset ℤ → Prop)
    (hP : ∀ b ∈ B, P (B.map (Equiv.addLeft (-b)).toEmbedding)) (hP0 : ∀ Λ, P Λ → (0 : ℤ) ∈ Λ)
    (x : ℤ → Bool) :
    (∑' Λ : {Λ : Finset ℤ // P Λ}, (patternPotential B hB g hg).val Λ.1 x) =
      ∑ b ∈ B, g (shift (-b) x) := by
  let f : {b : ℤ // b ∈ B} → {Λ : Finset ℤ // P Λ} :=
    fun b ↦ ⟨B.map (Equiv.addLeft (-b.1)).toEmbedding, hP b.1 b.2⟩
  have hfinj : Function.Injective f := fun _ _ h ↦ Subtype.ext <| by
    have := map_addLeft_inj hB (congrArg Subtype.val h); omega
  rw [tsum_eq_sum (s := B.attach.image f)]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ hfinj h, ← Finset.sum_attach B (fun b ↦ g (shift (-b) x))]
    exact Finset.sum_congr rfl fun b _ ↦ patternPotential_val_translate B hB g hg (-b.1) x
  · intro Λ hΛ
    refine patternPotential_val_eq_zero B hB g hg (fun d hd ↦ ?_) x
    obtain ⟨b, hb, hdb⟩ := Finset.mem_map.mp (hd ▸ hP0 Λ.1 Λ.2)
    have hd' : d = -b := by dsimp at hdb; omega
    exact hΛ (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _,
      Subtype.ext (by simp [f, hd, hd'])⟩)
end PatternPotential

/-- Counterexample to equality in the shift ratio identity on line 600 of the source paper: for a
shift-invariant 3-body potential on `ℤ → Bool`, `r_{[0, 1]}(f_1) < r_{[-1, 0]}(f_0)`. -/
theorem line600_fplusvar_strict_lt :
    ∃ (V : Specification ℤ Bool) (hpos : V.IsPositive) (hcont : V.IsContinuous)
      (hshift : V.IsShiftInvariant) (s : Bool),
      ratioSup (Set.Icc (-(0 : ℤ)) (0 + 1 : ℤ))
        ((SpecSeq.ofShiftSpec V hpos hcont hshift s).f 1) <
      ratioSup (Set.Icc (-(0 : ℤ) - 1) (0 : ℤ))
        ((SpecSeq.ofShiftSpec V hpos hcont hshift s).f 0) := by
  let B : Finset ℤ := {0, 1, 2}; have hB : B.Nonempty := ⟨0, by simp [B]⟩
  let g : (ℤ → Bool) → ℝ := fun x ↦ if x 0 && x 1 && x 2 then 1 else 0
  have hg : Measurable[cylinderEvents (B : Set ℤ)] g :=
    (measurable_of_countable fun p : (Bool × Bool) × Bool ↦
      if p.1.1 && p.1.2 && p.2 then (1 : ℝ) else 0).comp
      (((measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ Bool) (by simp [B])).prodMk
        (measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ Bool) (by simp [B]))).prodMk
        (measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ Bool) (by simp [B])))
  let Φ := patternPotential B hB g hg; have hsum := patternPotential_isSummable B hB g hg
  let V := Specification.ofPotential Φ hsum
  have hpos := Specification.isPositive_ofPotential Φ hsum
  have hcont := Specification.isContinuous_ofPotential Φ hsum
  have hshift := Specification.isShiftInvariant_ofPotential Φ hsum
    (patternPotential_isShiftInvariant B hB g hg)
  refine ⟨V, hpos, hcont, hshift, false, ?_⟩
  let seq := SpecSeq.ofShiftSpec V hpos hcont hshift false
  have hH : ∀ z : ℤ → Bool, Φ.hamiltonian {0} z =
      (if z (-2) && z (-1) && z 0 then (1 : ℝ) else 0) +
      (if z (-1) && z 0 && z 1 then (1 : ℝ) else 0) +
      (if z 0 && z 1 && z 2 then (1 : ℝ) else 0) := fun z ↦ by
    rw [InteractionPotential.hamiltonian_def,
      patternPotential_tsum_zero B hB g hg (fun K ↦ K.Nonempty ∧ ¬ Disjoint K {0})
        (fun b hb ↦ ⟨hB.map, Finset.not_disjoint_iff.mpr
          ⟨0, Finset.mem_map.mpr ⟨b, hb, by dsimp; omega⟩, by simp⟩⟩)
        (fun _ hK ↦ by simpa using hK.2) z,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [g, shift_apply]; norm_num; ring
  have hf0 : ∀ z : ℤ → Bool, seq.f 0 z = Real.exp (-Φ.hamiltonian {0} z) := fun z ↦ by
    rw [SpecSeq.ofShiftSpec_f_zero]; simp only [V, Specification.ofPotential_phi]
    rw [sumOutside_eq_of_agreeOn_compl (show agreeOn (({0} : Finset ℤ) : Set ℤ)ᶜ
          (updateCoord z 0 false) z from agreeOn_iff.mpr fun k hk ↦
            updateCoord_of_ne (by simpa using hk)) (fun y ↦ Real.exp (-Φ.hamiltonian {0} y)),
      div_div_div_cancel_right₀ (sumOutside_pos {0} z fun _ ↦ Real.exp_pos _).ne',
      show Φ.hamiltonian {0} (updateCoord z 0 false) = 0 by rw [hH]; simp [updateCoord_same],
      neg_zero, Real.exp_zero, div_one]
  have h1_le : ratioSup (Set.Icc (-(0 : ℤ)) (0 + 1 : ℤ)) (seq.f 1) ≤ Real.exp 1 := by
    refine ratioSup_le (Real.exp_pos 1).le fun x y _ ↦ ?_
    have hstep : ∀ u : ℤ → Bool, Real.exp (-1) ≤ seq.f 1 u ∧ seq.f 1 u ≤ 1 := fun u ↦ by
      rw [SpecSeq.ofShiftSpec_f_eq, hf0, hH]
      set w := shift ((1 : ℕ) : ℤ) (patch (Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ)) u (fun _ ↦ false))
      have hw : w (-1) = false := by
        simp only [w, shift_apply, Nat.cast_one, add_neg_cancel]
        rw [patch_of_mem (by simp : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ))]
      rw [hw]; simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add]
      cases (w 0 && w 1 && w 2) <;> simp [Real.exp_le_one_iff]
    calc seq.f 1 x / seq.f 1 y ≤ 1 / Real.exp (-1) :=
          div_le_div₀ zero_le_one (hstep x).2 (Real.exp_pos (-1)) (hstep y).1
      _ = Real.exp 1 := by rw [one_div, ← Real.exp_neg, neg_neg]
  have h0_ge : Real.exp 3 ≤ ratioSup (Set.Icc (-(0 : ℤ) - 1) (0 : ℤ)) (seq.f 0) := by
    let z₁ : ℤ → Bool := fun k ↦ decide (k = -1 ∨ k = 0); let z₂ : ℤ → Bool := fun _ ↦ true
    have hag : agreeOn (Set.Icc (-(0 : ℤ) - 1) (0 : ℤ)) z₁ z₂ := agreeOn_iff.mpr fun k hk ↦ by
      simp only [Set.mem_Icc] at hk; simp [z₁, z₂, show k = -1 ∨ k = 0 by omega]
    calc Real.exp 3 = seq.f 0 z₁ / seq.f 0 z₂ := by
          rw [show seq.f 0 z₁ = 1 by rw [hf0, hH]; norm_num [z₁],
            show seq.f 0 z₂ = Real.exp (-3) by rw [hf0, hH]; norm_num [z₂],
            one_div, ← Real.exp_neg, neg_neg]
      _ ≤ ratioSup (Set.Icc (-(0 : ℤ) - 1) (0 : ℤ)) (seq.f 0) :=
          div_le_ratioSup (SpecSeq.eratioSup_ofShiftSpec_f_zero_ne_top V hpos hcont hshift false _)
            hag
  exact h1_le.trans_lt ((Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 3)).trans_le h0_ge)

end ShiftSpec

/-! ### Converse: specification determined by an exhausting specification sequence -/

section ConverseSpecSeq

namespace Specification
section DefOfSpecSeq
variable {I S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] (seq : SpecSeq I S)

omit [Fintype S] [Nonempty S] in
private lemma exists_subset_Λ (hexh : ∀ i : I, ∃ n : ℕ, i ∈ seq.Λ n) (Λ : Finset I) :
    ∃ n : ℕ, Λ ⊆ seq.Λ n := by
  classical
  induction Λ using Finset.induction with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert a s _ ih =>
    obtain ⟨n₁, hn₁⟩ := hexh a; obtain ⟨n₂, hn₂⟩ := ih
    exact ⟨max n₁ n₂, Finset.insert_subset (seq.monotone_Λ (le_max_left _ _) hn₁)
      (hn₂.trans (seq.monotone_Λ (le_max_right _ _)))⟩
omit [Fintype S] [Nonempty S] in
private noncomputable def coverIdx (hexh : ∀ i : I, ∃ n : ℕ, i ∈ seq.Λ n) (Λ : Finset I) : ℕ := by
  classical exact Nat.find (exists_subset_Λ seq hexh Λ)
omit [Fintype S] [Nonempty S] in
private lemma subset_Λ_coverIdx (hexh : ∀ i : I, ∃ n : ℕ, i ∈ seq.Λ n) (Λ : Finset I) :
    Λ ⊆ seq.Λ (coverIdx seq hexh Λ) := by
  classical exact Nat.find_spec (exists_subset_Λ seq hexh Λ)
private lemma weight_div_sumOutside_eq_of_le {Λ : Finset I} {m n : ℕ} (hΛ : Λ ⊆ seq.Λ m)
    (hmn : m ≤ n) (x : I → S) :
    seq.weight n x / sumOutside Λ x (seq.weight n) =
      seq.weight m x / sumOutside Λ x (seq.weight m) := by
  classical
  have hsum : sumOutside Λ x (seq.weight n) =
      sumOutside Λ x (seq.weight m) * sumOutside (seq.Λ m) x (seq.weight n) := by
    rw [sumOutside_def, sumOutside_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [seq.weight_consistent hmn (patch Λ x ζ)]
    exact congrArg (seq.weight m (patch Λ x ζ) * ·) (sumOutside_eq_of_agreeOn_compl
      (agreeOn_mono (Set.compl_subset_compl.mpr hΛ) (agreeOn_patch_compl Λ x ζ)) _)
  rw [seq.weight_consistent hmn x, hsum,
    mul_div_mul_right _ _ (sumOutside_pos (seq.Λ m) x (seq.weight_pos n)).ne']
private lemma weight_div_sumOutside_indep {Λ : Finset I} {m n : ℕ} (hm : Λ ⊆ seq.Λ m)
    (hn : Λ ⊆ seq.Λ n) (x : I → S) :
    seq.weight m x / sumOutside Λ x (seq.weight m) =
      seq.weight n x / sumOutside Λ x (seq.weight n) :=
  (weight_div_sumOutside_eq_of_le seq hm (le_max_left m n) x).symm.trans
    (weight_div_sumOutside_eq_of_le seq hn (le_max_right m n) x)
omit [Nonempty S] [MeasurableSpace S] in
private lemma sumOutside_div_sumOutside_of_subset {K Λ : Finset I} (hKΛ : K ⊆ Λ) (x : I → S)
    (g : (I → S) → ℝ) :
    sumOutside K x (fun y ↦ g y / sumOutside Λ y g) = sumOutside K x g / sumOutside Λ x g := by
  classical
  rw [sumOutside_def, Finset.sum_congr rfl fun ζ _ ↦ by
      rw [div_eq_mul_inv, sumOutside_eq_of_agreeOn_compl
        (agreeOn_mono (Set.compl_subset_compl.mpr hKΛ) (agreeOn_patch_compl K x ζ))],
    ← Finset.sum_mul, ← sumOutside_def, div_eq_mul_inv]

/-- The unique positive specification determined by an exhausting specification sequence `seq`. -/
noncomputable def ofSpecSeq (hexh : ∀ i : I, ∃ n : ℕ, i ∈ seq.Λ n) : Specification I S where
  phi Λ x := seq.weight (coverIdx seq hexh Λ) x / sumOutside Λ x (seq.weight (coverIdx seq hexh Λ))
  nonneg Λ x := div_nonneg (seq.weight_pos _ x).le
    (sumOutside_nonneg Λ x fun y ↦ (seq.weight_pos _ y).le)
  measurable Λ := (seq.measurable_weight _).div (measurable_sumOutside Λ (seq.measurable_weight _))
  sum_eq_one Λ x _ := by
    rw [sumOutside_div_sumOutside_of_subset Subset.rfl x,
      div_self (sumOutside_pos Λ x (seq.weight_pos _)).ne']
  consistent {K Λ} _ hKΛ x := by
    rw [weight_div_sumOutside_indep seq (subset_Λ_coverIdx seq hexh K)
        (hKΛ.trans (subset_Λ_coverIdx seq hexh Λ)) x,
      sumOutside_div_sumOutside_of_subset hKΛ x,
      div_mul_div_cancel₀ (sumOutside_pos K x (seq.weight_pos _)).ne']

variable (hexh : ∀ i : I, ∃ n : ℕ, i ∈ seq.Λ n)

/-- Formula for `(Specification.ofSpecSeq seq hexh).phi Λ` from any covering index `Λ ⊆ seq.Λ n`. -/
theorem ofSpecSeq_phi_eq {Λ : Finset I} {n : ℕ} (hΛn : Λ ⊆ seq.Λ n) (x : I → S) :
    (ofSpecSeq seq hexh).phi Λ x = seq.weight n x / sumOutside Λ x (seq.weight n) :=
  weight_div_sumOutside_indep seq (subset_Λ_coverIdx seq hexh Λ) hΛn x
/-- `seq` is a specification sequence for `Specification.ofSpecSeq seq hexh`. -/
theorem ofSpecSeq_isFor : seq.IsFor (ofSpecSeq seq hexh) :=
  (SpecSeq.isFor_iff_phi_eq_weight seq _).mpr fun n x ↦ by
    rw [ofSpecSeq_phi_eq seq hexh Subset.rfl x, seq.sumOutside_weight n x, div_one]
/-- `Specification.ofSpecSeq seq hexh` is positive. -/
theorem ofSpecSeq_isPositive : (ofSpecSeq seq hexh).IsPositive :=
  (isPositive_iff _).mpr fun Λ x _ ↦
    div_pos (seq.weight_pos _ x) (sumOutside_pos Λ x (seq.weight_pos _))
/-- `Specification.ofSpecSeq seq hexh` is continuous when `seq` is continuous. -/
theorem ofSpecSeq_isContinuous [TopologicalSpace S] (hcont : seq.IsContinuous) :
    (ofSpecSeq seq hexh).IsContinuous := by
  rw [isContinuous_iff]; intro Λ _
  have hw : ∀ n, Continuous (seq.weight n) := fun n ↦ by
    rw [show seq.weight n = fun y ↦ (∏ j ∈ Finset.range (n + 1), seq.f j y) /
        sumOutside (seq.Λ n) y (fun z ↦ ∏ j ∈ Finset.range (n + 1), seq.f j z) from
      funext (seq.weight_def n)]
    have hp : Continuous fun y : I → S ↦ ∏ j ∈ Finset.range (n + 1), seq.f j y :=
      continuous_finsetProd _ fun j _ ↦ (SpecSeq.isContinuous_iff seq).mp hcont j
    exact hp.div (continuous_sumOutside (seq.Λ n) hp) fun y ↦
      (sumOutside_pos (seq.Λ n) y fun z ↦ Finset.prod_pos fun j _ ↦ seq.pos j z).ne'
  exact (hw _).div (continuous_sumOutside Λ (hw _)) fun x ↦
    (sumOutside_pos Λ x (seq.weight_pos _)).ne'
/-- Uniqueness of the specification determined by an exhausting specification sequence on all
nonempty finite volumes. -/
theorem ofSpecSeq_unique (V' : Specification I S) (hfor : seq.IsFor V') {Λ : Finset I}
    (hΛ : Λ.Nonempty) (x : I → S) : V'.phi Λ x = (ofSpecSeq seq hexh).phi Λ x := by
  obtain ⟨n, hΛn⟩ := exists_subset_Λ seq hexh Λ
  rw [ofSpecSeq_phi_eq seq hexh hΛn x]
  have hcons := V'.consistent hΛ hΛn x
  rw [funext ((SpecSeq.isFor_iff_phi_eq_weight seq V').mp hfor n)] at hcons
  exact eq_div_of_mul_eq (sumOutside_pos Λ x (seq.weight_pos n)).ne' hcons.symm

end DefOfSpecSeq
end Specification
end ConverseSpecSeq

/-! ### Interaction potential specification sequence and tail variation bounds -/

section PotentialSpecSeq

namespace InteractionPotential
variable {S : Type*} [MeasurableSpace S]

/-- Right-tail potential variation
$\sum_{\Lambda \ni 0,\, \Lambda \cap [m, \infty) \ne \emptyset} \mathrm{var}(\Phi_\Lambda)$. -/
noncomputable def rightTailVar (Φ : InteractionPotential ℤ S) (m : ℤ) : ℝ :=
  ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, m ≤ k}, Φ.potVar Λ.1
/-- Definitional unfolding of `rightTailVar`. -/
theorem rightTailVar_def (Φ : InteractionPotential ℤ S) (m : ℤ) : Φ.rightTailVar m =
    ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, m ≤ k}, Φ.potVar Λ.1 := by rfl
/-- Nonnegativity of `rightTailVar`. -/
theorem rightTailVar_nonneg (Φ : InteractionPotential ℤ S) (m : ℤ) : 0 ≤ Φ.rightTailVar m :=
  tsum_nonneg fun Λ ↦ Φ.potVar_nonneg Λ.1
/-- Left-tail potential variation
$\sum_{\Lambda \ni 0,\, \Lambda \cap (-\infty, -m] \ne \emptyset} \mathrm{var}(\Phi_\Lambda)$. -/
noncomputable def leftTailVar (Φ : InteractionPotential ℤ S) (m : ℤ) : ℝ :=
  ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, k ≤ -m}, Φ.potVar Λ.1
/-- Definitional unfolding of `leftTailVar`. -/
theorem leftTailVar_def (Φ : InteractionPotential ℤ S) (m : ℤ) : Φ.leftTailVar m =
    ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, k ≤ -m}, Φ.potVar Λ.1 := by rfl
/-- Nonnegativity of `leftTailVar`. -/
theorem leftTailVar_nonneg (Φ : InteractionPotential ℤ S) (m : ℤ) : 0 ≤ Φ.leftTailVar m :=
  tsum_nonneg fun Λ ↦ Φ.potVar_nonneg Λ.1

private def negTailEquiv (m : ℤ) :
    {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, k ≤ -m} ≃
      {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, m ≤ k} :=
  let f : ∀ {P Q : ℤ → Prop}, (∀ k, P k → Q (-k)) →
      {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, P k} →
      {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, Q k} := fun hPQ Λ ↦
    ⟨Λ.1.map (Equiv.neg ℤ).toEmbedding, Finset.mem_map.mpr ⟨0, Λ.2.1, by simp⟩,
      let ⟨k, hk, hP⟩ := Λ.2.2; ⟨-k, Finset.mem_map.mpr ⟨k, hk, rfl⟩, hPQ k hP⟩⟩
  ⟨f fun _ h ↦ by omega, f fun _ h ↦ by omega,
    fun _ ↦ Subtype.ext (by ext a; simp [f]), fun _ ↦ Subtype.ext (by ext a; simp [f])⟩

/-- For a reflection-invariant potential, the left- and right-tail variations coincide. -/
theorem leftTailVar_eq_rightTailVar_of_isReflectionInvariant (Φ : InteractionPotential ℤ S)
    (hrefl : Φ.IsReflectionInvariant) (m : ℤ) : Φ.leftTailVar m = Φ.rightTailVar m := by
  rw [leftTailVar_def, rightTailVar_def, ← Equiv.tsum_eq (negTailEquiv m)]
  exact tsum_congr fun Λ ↦ (Φ.potVar_map_neg hrefl ⟨0, Λ.2.1⟩).symm

/-- For a shift-invariant pair potential (`Φ_Λ = 0` whenever `|Λ| ≠ 2`), the left- and right-tail
variations coincide. -/
theorem leftTailVar_eq_rightTailVar_of_pair (Φ : InteractionPotential ℤ S)
    (hshift : Φ.IsShiftInvariant) (hpair : ∀ Λ : Finset ℤ, Λ.card ≠ 2 → Φ.val Λ = 0) (m : ℤ) :
    Φ.leftTailVar m = Φ.rightTailVar m := by
  by_cases hm : m ≤ 0
  · let e : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, k ≤ -m} ≃
        {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, m ≤ k} :=
      ⟨fun Λ ↦ ⟨Λ.1, Λ.2.1, ⟨0, Λ.2.1, hm⟩⟩, fun Λ ↦ ⟨Λ.1, Λ.2.1, ⟨0, Λ.2.1, by omega⟩⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [leftTailVar_def, rightTailVar_def, ← e.tsum_eq]; rfl
  · rw [leftTailVar_def, rightTailVar_def, ← Equiv.tsum_eq (negTailEquiv m)]
    refine tsum_congr fun Λ ↦ ?_
    change Φ.potVar Λ.1 = Φ.potVar (Λ.1.map (Equiv.neg ℤ).toEmbedding)
    by_cases hc : Λ.1.card = 2
    · obtain ⟨k, hk, hkm⟩ := Λ.2.2
      have hΛeq : Λ.1 = {0, k} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset Λ.2.1 (Finset.singleton_subset_iff.mpr hk))
        (by rw [hc, Finset.card_pair (by omega : (0 : ℤ) ≠ k)])).symm
      have hmap : Λ.1.map (Equiv.neg ℤ).toEmbedding = Λ.1.map (Equiv.addLeft (-k)).toEmbedding := by
        rw [hΛeq]; ext a; simp; omega
      rw [hmap, Φ.potVar_map_addLeft hshift (-k) ⟨0, Λ.2.1⟩]
    · have h0 : ∀ K : Finset ℤ, K.card ≠ 2 → Φ.potVar K = 0 := fun K hK ↦ le_antisymm
        (Φ.potVar_le_of_forall le_rfl fun _ _ ↦ by simp [hpair K hK]) (Φ.potVar_nonneg K)
      rw [h0 _ hc, h0 _ (by rw [Finset.card_map]; exact hc)]

end InteractionPotential

private lemma measurable_tsum_of {α ι : Type*} [Countable ι] (m : MeasurableSpace α)
    {f : ι → α → ℝ} (hf : ∀ i, Measurable[m] (f i)) :
    Measurable[m] (fun x ↦ ∑' i, f i x) := let _ : MeasurableSpace α := m; Measurable.tsum hf
private abbrev potStepIdx (n : ℕ) :=
  {Λ : Finset ℤ // (n : ℤ) ∈ Λ ∧ Disjoint Λ (Finset.Ico (0 : ℤ) (n : ℤ))}
private lemma summable_potVar_sub {S : Type*} [Finite S] [MeasurableSpace S]
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (a : ℤ) (P : Finset ℤ → Prop) :
    Summable fun Λ : {Λ : Finset ℤ // a ∈ Λ ∧ P Λ} ↦ Φ.potVar Λ.1 :=
  (Φ.summable_potVar_mem hsum a).comp_injective
    (i := fun Λ : {Λ : Finset ℤ // a ∈ Λ ∧ P Λ} ↦ (⟨Λ.1, Λ.2.1⟩ : {Λ : Finset ℤ // a ∈ Λ}))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {Λ : Finset ℤ // a ∈ Λ} → Finset ℤ) h)

section StepHelpers
variable {S : Type*} [Finite S] [MeasurableSpace S] (Φ : InteractionPotential ℤ S)

omit [Finite S] in
private lemma summable_potNorm_step (hsum : Φ.IsSummablePotential) (n : ℕ) :
    Summable fun Λ : potStepIdx n ↦ Φ.potNorm Λ.1 :=
  ((InteractionPotential.isSummablePotential_iff Φ).mp hsum (n : ℤ)).comp_injective
    (i := fun Λ : potStepIdx n ↦ (⟨Λ.1, Λ.2.1⟩ : {Λ : Finset ℤ // (n : ℤ) ∈ Λ}))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {Λ : Finset ℤ // (n : ℤ) ∈ Λ} → Finset ℤ) h)
private lemma summable_val_step (hsum : Φ.IsSummablePotential) (n : ℕ) (x : ℤ → S) :
    Summable fun Λ : potStepIdx n ↦ Φ.val Λ.1 x :=
  (summable_potNorm_step Φ hsum n).of_norm_bounded fun Λ ↦ by
    simpa [Real.norm_eq_abs] using Φ.abs_val_le_potNorm Λ.1 x
private noncomputable def potentialStepSum (n : ℕ) (x : ℤ → S) : ℝ :=
  ∑' Λ : potStepIdx n, Φ.val Λ.1 x
private lemma abs_potentialStepSum_le (hsum : Φ.IsSummablePotential) (n : ℕ) (x : ℤ → S) :
    |potentialStepSum Φ n x| ≤ ∑' Λ : potStepIdx n, Φ.potNorm Λ.1 :=
  have hb : ∀ Λ : potStepIdx n, ‖Φ.val Λ.1 x‖ ≤ Φ.potNorm Λ.1 := fun Λ ↦ by
    simpa [Real.norm_eq_abs] using Φ.abs_val_le_potNorm Λ.1 x
  have hnorm := (summable_potNorm_step Φ hsum n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  (Real.norm_eq_abs _).symm.trans_le
    ((norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hb (summable_potNorm_step Φ hsum n)))
private lemma measurable_potentialStepSum (hsum : Φ.IsSummablePotential) (n : ℕ)
    (m : MeasurableSpace (ℤ → S)) (hm : ∀ Λ : potStepIdx n, Measurable[m] (Φ.val Λ.1)) :
    Measurable[m] (potentialStepSum Φ n) := by
  let supp : Set (potStepIdx n) := Function.support fun Λ ↦ Φ.potNorm Λ.1
  have : Countable supp := (summable_potNorm_step Φ hsum n).countable_support.to_subtype
  have heq : potentialStepSum Φ n = fun x ↦ ∑' Λ : supp, Φ.val Λ.1.1 x := funext fun x ↦ by
    refine (tsum_subtype_eq_of_support_subset (s := supp) fun Λ hΛ ↦ ?_).symm
    contrapose hΛ; have hle := Φ.abs_val_le_potNorm Λ.1 x
    rw [show Φ.potNorm Λ.1 = 0 by simpa [supp] using hΛ, abs_nonpos_iff] at hle; simp [hle]
  rw [heq]; exact measurable_tsum_of m fun Λ ↦ hm Λ.1

namespace SpecSeq
/-- Specification sequence `{[0, n], f_n}` associated with a summable interaction potential `Φ`. -/
noncomputable def ofPotential (hsum : Φ.IsSummablePotential) : SpecSeq ℤ S :=
  ofNatInterval (fun n x ↦ Real.exp (-potentialStepSum Φ n x)) (fun _ _ ↦ Real.exp_pos _)
    (fun n ↦ ⟨Real.exp (∑' Λ : potStepIdx n, Φ.potNorm Λ.1), fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (abs_potentialStepSum_le Φ hsum n x))⟩)
    (measurable_potentialStepSum Φ hsum 0 _ fun Λ ↦ Φ.measurable_val Λ.1).neg.exp
    (fun n ↦ (measurable_potentialStepSum Φ hsum (n + 1) _ fun Λ ↦ by
      have hsub : (Λ.1 : Set ℤ) ⊆ ((Finset.Icc (0 : ℤ) (n : ℤ) : Set ℤ)ᶜ) := fun k hk hmem ↦
        Finset.disjoint_left.mp Λ.2.2 hk (by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hmem; simp only [Finset.mem_Ico]; omega)
      exact (Φ.measurable Λ.1).mono (cylinderEvents_mono hsub) le_rfl).neg.exp)
variable (hsum : Φ.IsSummablePotential)
/-- Volume sequence of `SpecSeq.ofPotential`. -/
@[simp] theorem ofPotential_Λ (n : ℕ) :
    (ofPotential Φ hsum).Λ n = Finset.Icc (0 : ℤ) (n : ℤ) := ofNatInterval_Λ ..
/-- Weight evaluation of `SpecSeq.ofPotential`. -/
@[simp] theorem ofPotential_f_apply (n : ℕ) (x : ℤ → S) :
    (ofPotential Φ hsum).f n x =
      Real.exp (-∑' Λ : {Λ : Finset ℤ // (n : ℤ) ∈ Λ ∧ Disjoint Λ (Finset.Ico (0 : ℤ) (n : ℤ))},
        Φ.val Λ.1 x) := congrFun (ofNatInterval_f ..) x
/-- Continuity of `SpecSeq.ofPotential` when `S` carries the discrete topology. -/
theorem ofPotential_isContinuous [TopologicalSpace S] [DiscreteTopology S] :
    (ofPotential Φ hsum).IsContinuous := by
  rw [isContinuous_iff]; intro n
  rw [show (ofPotential Φ hsum).f n = fun x ↦ Real.exp (-potentialStepSum Φ n x) from
    funext (ofPotential_f_apply Φ hsum n)]
  exact (continuous_tsum (fun Λ ↦ Φ.continuous_val Λ.1) (summable_potNorm_step Φ hsum n)
    fun Λ x ↦ by simpa [Real.norm_eq_abs] using Φ.abs_val_le_potNorm Λ.1 x).neg.rexp
private lemma sum_potentialStepSum_eq_hamiltonian (hsum : Φ.IsSummablePotential) (n : ℕ)
    (x : ℤ → S) :
    (∑ j ∈ Finset.range (n + 1), potentialStepSum Φ j x) =
      Φ.hamiltonian (Finset.Icc (0 : ℤ) (n : ℤ)) x := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, InteractionPotential.hamiltonian_def]; unfold potentialStepSum
    let e : potStepIdx 0 ≃
        {K : Finset ℤ // K.Nonempty ∧ ¬ Disjoint K (Finset.Icc (0 : ℤ) (0 : ℤ))} :=
      ⟨fun Λ ↦ ⟨Λ.1, ⟨0, Λ.2.1⟩, Finset.not_disjoint_iff.mpr ⟨0, Λ.2.1, by simp⟩⟩,
       fun K ↦ ⟨K.1, let ⟨k, hkK, hkI⟩ := Finset.not_disjoint_iff.mp K.2.2;
          (show k = ((0 : ℕ) : ℤ) by simp only [Finset.mem_Icc] at hkI; omega) ▸ hkK, by simp⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact e.tsum_eq fun K ↦ Φ.val K.1 x
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    let A := {K : Finset ℤ // K.Nonempty ∧ ¬ Disjoint K (Finset.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ))}
    let p : Set A := {K | ¬ Disjoint K.1 (Finset.Icc (0 : ℤ) (n : ℤ))}
    have hts := (Φ.summable_val_not_disjoint hsum
      (Finset.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ)) x).tsum_subtype_add_tsum_subtype_compl p
    have hIco : Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ) = Finset.Icc (0 : ℤ) (n : ℤ) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.cast_succ]; omega
    let e1 : {K : A // K ∈ p} ≃
        {K : Finset ℤ // K.Nonempty ∧ ¬ Disjoint K (Finset.Icc (0 : ℤ) (n : ℤ))} :=
      ⟨fun K ↦ ⟨K.1.1, K.1.2.1, K.2⟩,
       fun K ↦ ⟨⟨K.1, K.2.1, let ⟨k, hkK, hkI⟩ := Finset.not_disjoint_iff.mp K.2.2;
          Finset.not_disjoint_iff.mpr ⟨k, hkK, by simp only [Finset.mem_Icc] at hkI ⊢; omega⟩⟩,
          K.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e2 : {K : A // K ∉ p} ≃ potStepIdx (n + 1) :=
      ⟨fun K ↦ ⟨K.1.1, by
          obtain ⟨k, hkK, hkI⟩ := Finset.not_disjoint_iff.mp K.1.2.2
          have hkn : k = ((n + 1 : ℕ) : ℤ) := by
            by_contra hne
            exact Finset.disjoint_left.mp (not_not.mp K.2) hkK
              (by simp only [Finset.mem_Icc] at hkI ⊢; omega)
          exact hkn ▸ hkK, by rw [hIco]; exact not_not.mp K.2⟩,
       fun Λ ↦ ⟨⟨Λ.1, ⟨((n + 1 : ℕ) : ℤ), Λ.2.1⟩, Finset.not_disjoint_iff.mpr
          ⟨((n + 1 : ℕ) : ℤ), Λ.2.1, Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, le_rfl⟩⟩⟩,
          not_not.mpr (hIco ▸ Λ.2.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [InteractionPotential.hamiltonian_def, InteractionPotential.hamiltonian_def,
      show potentialStepSum Φ (n + 1) x = ∑' Λ : potStepIdx (n + 1), Φ.val Λ.1 x from rfl,
      ← hts, ← e1.tsum_eq (fun K ↦ Φ.val K.1 x), ← e2.tsum_eq (fun Λ ↦ Φ.val Λ.1 x)]; rfl
private lemma ofPotential_eratioSup_ne_top (i : ℕ) (Δ : Set ℤ) :
    eratioSup Δ ((ofPotential Φ hsum).f i) ≠ ⊤ := by
  let M := ∑' Λ : potStepIdx i, Φ.potNorm Λ.1
  refine ((eratioSup_le_ofReal (c := Real.exp (2 * M)) fun x y _ ↦ ?_).trans_lt
    ENNReal.ofReal_lt_top).ne
  rw [ofPotential_f_apply, ofPotential_f_apply, ← Real.exp_sub]; refine Real.exp_le_exp.mpr ?_
  have hx := (abs_le.mp (abs_potentialStepSum_le Φ hsum i x)).1
  have hy := (abs_le.mp (abs_potentialStepSum_le Φ hsum i y)).2
  change -potentialStepSum Φ i x - -potentialStepSum Φ i y ≤ 2 * M; linarith

private lemma ofPotential_log_ratioSup_le [Nonempty S] (i : ℕ) {Δ : Set ℤ} {P : Finset ℤ → Prop}
    (hP : ∀ Λ : Finset ℤ, (∀ k ∈ Λ, k ∈ Δ) ∨ P Λ) :
    Real.log (ratioSup Δ ((ofPotential Φ hsum).f i)) ≤
      ∑' Λ : {Λ : Finset ℤ // (i : ℤ) ∈ Λ ∧ P Λ}, Φ.potVar Λ.1 := by
  classical
  have hpos : 0 < ratioSup Δ ((ofPotential Φ hsum).f i) :=
    zero_lt_one.trans_le (one_le_ratioSup_of_ne_top ((ofPotential Φ hsum).pos i)
      (ofPotential_eratioSup_ne_top Φ hsum i Δ))
  refine (Real.log_le_iff_le_exp hpos).mpr (ratioSup_le (Real.exp_pos _).le fun x y hxy ↦ ?_)
  rw [ofPotential_f_apply, ofPotential_f_apply, ← Real.exp_sub]; refine Real.exp_le_exp.mpr ?_
  rw [show -(∑' Λ : potStepIdx i, Φ.val Λ.1 x) - -(∑' Λ : potStepIdx i, Φ.val Λ.1 y) =
      ∑' Λ : potStepIdx i, (Φ.val Λ.1 y - Φ.val Λ.1 x) by
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg,
      ← (summable_val_step Φ hsum i y).tsum_sub (summable_val_step Φ hsum i x)]]
  have hsum_ind : Summable fun Λ : potStepIdx i ↦ if P Λ.1 then Φ.potVar Λ.1 else 0 :=
    (summable_potVar_sub Φ hsum (i : ℤ) _).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> [exact Φ.potVar_nonneg _; exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact Φ.potVar_nonneg _])
  have hle1 : (∑' Λ : potStepIdx i, (Φ.val Λ.1 y - Φ.val Λ.1 x)) ≤
      ∑' Λ : potStepIdx i, if P Λ.1 then Φ.potVar Λ.1 else 0 :=
    ((summable_val_step Φ hsum i y).sub (summable_val_step Φ hsum i x)).tsum_le_tsum (fun Λ ↦ by
      by_cases hp : P Λ.1
      · simp only [hp, ↓reduceIte]; exact Φ.sub_val_le_potVar Λ.1 y x
      · simp only [hp, ↓reduceIte]
        rw [Φ.val_eq_of_agreeOn Λ.1 (agreeOn_iff.mpr fun k hk ↦
          (agreeOn_iff.mp hxy k ((hP Λ.1).resolve_right hp k hk)).symm), sub_self]) hsum_ind
  let s : Set (potStepIdx i) := {Λ | P Λ.1}
  let Q := {Λ : Finset ℤ // (i : ℤ) ∈ Λ ∧ P Λ}
  have hsub_eq : (∑' Λ : potStepIdx i, if P Λ.1 then Φ.potVar Λ.1 else 0) =
      ∑' Λ : s, Φ.potVar Λ.1.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := s)
      (f := fun Λ : potStepIdx i ↦ if P Λ.1 then Φ.potVar Λ.1 else 0) fun Λ hΛ ↦ by
        by_contra hp; exact hΛ (by simp [show ¬ P Λ.1 from hp])]
    exact tsum_congr fun Λ ↦ by simp [show P Λ.1.1 from Λ.2]
  exact hle1.trans (hsub_eq.trans_le (tsum_comp_le_tsum_of_inj
    (summable_potVar_sub Φ hsum (i : ℤ) P) (fun _ ↦ Φ.potVar_nonneg _)
    (i := fun Λ : s ↦ (⟨Λ.1.1, Λ.1.2.1, Λ.2⟩ : Q))
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Q → Finset ℤ) h))))

/-- Right-tail variation bound $\log r_{(-\infty, i+n]}(f_i) \le \mathrm{rightTailVar}(n + 1)$. -/
theorem ofPotential_log_ratioSup_Iic_le [Nonempty S] (hshift : Φ.IsShiftInvariant) (i n : ℕ) :
    Real.log (ratioSup (Set.Iic (i + n : ℤ)) ((ofPotential Φ hsum).f i)) ≤
      Φ.rightTailVar (n + 1 : ℤ) := by
  refine (ofPotential_log_ratioSup_le Φ hsum i (P := fun Λ ↦ ∃ k ∈ Λ, (i + n + 1 : ℤ) ≤ k)
    fun Λ ↦ by
      by_cases h : ∀ k ∈ Λ, k ≤ (i + n : ℤ)
      · exact Or.inl h
      · push Not at h; obtain ⟨k, hk, hlt⟩ := h; exact Or.inr ⟨k, hk, by omega⟩).trans_eq ?_
  let e : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, (n + 1 : ℤ) ≤ k} ≃
      {Λ : Finset ℤ // (i : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, (i + n + 1 : ℤ) ≤ k} :=
    ⟨fun Λ ↦ ⟨Λ.1.map (Equiv.addLeft (i : ℤ)).toEmbedding,
        Finset.mem_map.mpr ⟨0, Λ.2.1, by simp⟩,
        let ⟨k, hk, hkn⟩ := Λ.2.2; ⟨(i : ℤ) + k, Finset.mem_map.mpr ⟨k, hk, rfl⟩, by omega⟩⟩,
     fun Λ ↦ ⟨Λ.1.map (Equiv.addLeft (-(i : ℤ))).toEmbedding,
        Finset.mem_map.mpr ⟨(i : ℤ), Λ.2.1, by simp⟩,
        let ⟨k, hk, hkn⟩ := Λ.2.2; ⟨-(i : ℤ) + k, Finset.mem_map.mpr ⟨k, hk, rfl⟩, by omega⟩⟩,
     fun _ ↦ Subtype.ext (by ext a; simp), fun _ ↦ Subtype.ext (by ext a; simp)⟩
  rw [InteractionPotential.rightTailVar_def, ← e.tsum_eq]
  exact tsum_congr fun Λ ↦ Φ.potVar_map_addLeft hshift (i : ℤ) ⟨0, Λ.2.1⟩

/-- Left-tail variation bound $\log r_{[-n, \infty)}(f_i) \le \mathrm{leftTailVar}(n + 1)$. -/
theorem ofPotential_log_ratioSup_Ici_le [Nonempty S] (hshift : Φ.IsShiftInvariant) (i n : ℕ) :
    Real.log (ratioSup (Set.Ici (-(n : ℤ))) ((ofPotential Φ hsum).f i)) ≤
      Φ.leftTailVar (n + 1 : ℤ) := by
  refine (ofPotential_log_ratioSup_le Φ hsum i (P := fun Λ ↦ ∃ k ∈ Λ, k ≤ -(n + 1 : ℤ))
    fun Λ ↦ by
      by_cases h : ∀ k ∈ Λ, -(n : ℤ) ≤ k
      · exact Or.inl h
      · push Not at h; obtain ⟨k, hk, hlt⟩ := h; exact Or.inr ⟨k, hk, by omega⟩).trans ?_
  let L := {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, k ≤ -(n + 1 : ℤ)}
  let Q := {Λ : Finset ℤ // (i : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, k ≤ -(n + 1 : ℤ)}
  let emb : Q → L := fun Λ ↦
    ⟨Λ.1.map (Equiv.addLeft (-(i : ℤ))).toEmbedding, Finset.mem_map.mpr ⟨(i : ℤ), Λ.2.1, by simp⟩,
      let ⟨k, hk, hkn⟩ := Λ.2.2; ⟨-(i : ℤ) + k, Finset.mem_map.mpr ⟨k, hk, rfl⟩, by omega⟩⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext <| by
    ext a; simpa [emb] using congrArg (fun S : Finset ℤ ↦ -(i : ℤ) + a ∈ S) (congrArg Subtype.val h)
  rw [InteractionPotential.leftTailVar_def,
    tsum_congr fun Λ : Q ↦ (Φ.potVar_map_addLeft hshift (-(i : ℤ)) ⟨(i : ℤ), Λ.2.1⟩).symm]
  exact tsum_comp_le_tsum_of_inj (summable_potVar_sub Φ hsum (0 : ℤ) _)
    (fun _ ↦ Φ.potVar_nonneg _) hemb

/-- Symmetric two-sided tail variation bound for reflection-invariant summable potentials. -/
theorem ofPotential_ipr_of_reflection [Nonempty S] (hshift : Φ.IsShiftInvariant)
    (hrefl : Φ.IsReflectionInvariant) (i n : ℕ) :
    max (Real.log (ratioSup (Set.Iic (i + n : ℤ)) ((ofPotential Φ hsum).f i)))
      (Real.log (ratioSup (Set.Ici (-(n : ℤ))) ((ofPotential Φ hsum).f i))) ≤
      Φ.rightTailVar (n + 1 : ℤ) :=
  max_le (ofPotential_log_ratioSup_Iic_le Φ hsum hshift i n)
    ((ofPotential_log_ratioSup_Ici_le Φ hsum hshift i n).trans_eq
      (Φ.leftTailVar_eq_rightTailVar_of_isReflectionInvariant hrefl (n + 1 : ℤ)))
/-- Symmetric two-sided tail variation bound for shift-invariant summable pair potentials. -/
theorem ofPotential_ipr_of_pair [Nonempty S] (hshift : Φ.IsShiftInvariant)
    (hpair : ∀ Λ : Finset ℤ, Λ.card ≠ 2 → Φ.val Λ = 0) (i n : ℕ) :
    max (Real.log (ratioSup (Set.Iic (i + n : ℤ)) ((ofPotential Φ hsum).f i)))
      (Real.log (ratioSup (Set.Ici (-(n : ℤ))) ((ofPotential Φ hsum).f i))) ≤
      Φ.rightTailVar (n + 1 : ℤ) :=
  max_le (ofPotential_log_ratioSup_Iic_le Φ hsum hshift i n)
    ((ofPotential_log_ratioSup_Ici_le Φ hsum hshift i n).trans_eq
      (Φ.leftTailVar_eq_rightTailVar_of_pair hshift hpair (n + 1 : ℤ)))
end SpecSeq
end StepHelpers

/-- `SpecSeq.ofPotential Φ hsum` represents `Specification.ofPotential Φ hsum`. -/
theorem SpecSeq.ofPotential_isFor {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) :
    (SpecSeq.ofPotential Φ hsum).IsFor (Specification.ofPotential Φ hsum) := by
  rw [SpecSeq.isFor_iff]; intro n x
  have hprod : ∀ y : ℤ → S, (∏ j ∈ Finset.range (n + 1), (SpecSeq.ofPotential Φ hsum).f j y) =
      Real.exp (-Φ.hamiltonian (Finset.Icc (0 : ℤ) (n : ℤ)) y) := fun y ↦ by
    rw [Finset.prod_congr rfl fun j _ ↦ SpecSeq.ofPotential_f_apply Φ hsum j y, ← Real.exp_sum,
      Finset.sum_neg_distrib]
    exact congrArg (fun r ↦ Real.exp (-r)) (SpecSeq.sum_potentialStepSum_eq_hamiltonian Φ hsum n y)
  simp only [SpecSeq.ofPotential_Λ, Specification.ofPotential_phi, hprod]

/-- Counterexample showing that for a general asymmetric shift-invariant finite-range 3-body
potential on `ℤ → Bool`, `log r_{[-1, ∞)}(f_0) = 2 > 1 = rightTailVar 2`. -/
theorem line627_ipr_counterexample :
    ∃ (Φ : InteractionPotential ℤ Bool) (hsum : Φ.IsSummablePotential),
      Φ.IsShiftInvariant ∧
      Real.log (ratioSup (Set.Ici (-1 : ℤ)) ((SpecSeq.ofPotential Φ hsum).f 0)) = 2 ∧
      Φ.rightTailVar 2 = 1 ∧
      Φ.rightTailVar 2 <
        Real.log (ratioSup (Set.Ici (-1 : ℤ)) ((SpecSeq.ofPotential Φ hsum).f 0)) := by
  let B : Finset ℤ := {0, 2, 3}; have hB : B.Nonempty := ⟨0, by simp [B]⟩
  let g : (ℤ → Bool) → ℝ := fun x ↦ if x 0 then 1 else 0
  have hg : Measurable[cylinderEvents (B : Set ℤ)] g :=
    (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else 0).comp
      (measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ Bool) (by simp [B]))
  let Φ := patternPotential B hB g hg; have hsum := patternPotential_isSummable B hB g hg
  refine ⟨Φ, hsum, patternPotential_isShiftInvariant B hB g hg, ?_⟩
  have hright : Φ.rightTailVar 2 = 1 := by
    rw [InteractionPotential.rightTailVar_def]
    let A0 : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, (2 : ℤ) ≤ k} :=
      ⟨B.map (Equiv.addLeft 0).toEmbedding, Finset.mem_map.mpr ⟨0, by simp [B], by simp⟩,
        ⟨2, Finset.mem_map.mpr ⟨2, by simp [B], by simp⟩, le_rfl⟩⟩
    rw [tsum_eq_single A0]
    · refine le_antisymm (Φ.potVar_le_of_forall zero_le_one fun x y ↦ by
          simp only [A0, Φ, patternPotential_val_translate, g, shift_apply, zero_add]
          cases x 0 <;> cases y 0 <;> norm_num) ?_
      have h := Φ.abs_sub_val_le_potVar A0.1 (fun _ ↦ true) (fun _ ↦ false)
      rw [show Φ.val A0.1 (fun _ ↦ true) = 1 from by
          dsimp only [A0, Φ]; rw [patternPotential_val_translate]; simp [g],
        show Φ.val A0.1 (fun _ ↦ false) = 0 from by
          dsimp only [A0, Φ]; rw [patternPotential_val_translate]; simp [g]] at h
      norm_num at h; exact h
    · intro Λ hΛ
      have hnot : ∀ d : ℤ, Λ.1 ≠ B.map (Equiv.addLeft d).toEmbedding := fun d hd ↦ by
        obtain ⟨b, hb, hbe⟩ := Finset.mem_map.mp (hd ▸ Λ.2.1)
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb; dsimp at hbe
        rcases hb with rfl | hb2
        · exact hΛ (Subtype.ext (by simp [A0, show d = 0 by omega, hd]))
        · obtain ⟨_, hk, hk2⟩ := Λ.2.2; obtain ⟨c, hc, hce⟩ := Finset.mem_map.mp (hd ▸ hk)
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hc; dsimp at hce; omega
      exact le_antisymm (Φ.potVar_le_of_forall le_rfl fun x y ↦ by
        rw [patternPotential_val_eq_zero B hB g hg hnot x,
          patternPotential_val_eq_zero B hB g hg hnot y]; norm_num) (Φ.potVar_nonneg Λ.1)
  have hf0 : ∀ x : ℤ → Bool, (SpecSeq.ofPotential Φ hsum).f 0 x =
      Real.exp (-((if x 0 then (1 : ℝ) else 0) + (if x (-2) then (1 : ℝ) else 0) +
        (if x (-3) then (1 : ℝ) else 0))) := fun x ↦ by
    rw [SpecSeq.ofPotential_f_apply]; congr 2
    rw [patternPotential_tsum_zero B hB g hg
      (fun Λ ↦ ((0 : ℕ) : ℤ) ∈ Λ ∧ Disjoint Λ (Finset.Ico (0 : ℤ) ((0 : ℕ) : ℤ)))
      (fun b hb ↦ ⟨Finset.mem_map.mpr ⟨b, hb, by dsimp; omega⟩, by simp⟩) (fun _ hΛ ↦ hΛ.1) x,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [g, shift_apply]; norm_num; ring
  have hrat : ratioSup (Set.Ici (-1 : ℤ)) ((SpecSeq.ofPotential Φ hsum).f 0) = Real.exp 2 := by
    refine le_antisymm (ratioSup_le (Real.exp_pos 2).le fun x y hxy ↦ ?_) ?_
    · rw [hf0 x, hf0 y, ← Real.exp_sub, agreeOn_iff.mp hxy 0 (by simp)]
      refine Real.exp_le_exp.mpr ?_
      cases x (-2) <;> cases x (-3) <;> cases y (-2) <;> cases y (-3) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
    · let x₀ : ℤ → Bool := fun _ ↦ false; let y₀ : ℤ → Bool := fun k ↦ decide (k < -1)
      have hag : agreeOn (Set.Ici (-1 : ℤ)) x₀ y₀ := agreeOn_iff.mpr fun k hk ↦ by
        simp only [Set.mem_Ici] at hk; simp [x₀, y₀, show ¬ k < -1 by omega]
      exact (show Real.exp 2 = (SpecSeq.ofPotential Φ hsum).f 0 x₀ /
          (SpecSeq.ofPotential Φ hsum).f 0 y₀ by
        rw [hf0 x₀, hf0 y₀, ← Real.exp_sub]; norm_num [x₀, y₀]).trans_le
        (div_le_ratioSup (SpecSeq.ofPotential_eratioSup_ne_top Φ hsum 0 _) hag)
  exact ⟨by rw [hrat, Real.log_exp], hright, by rw [hrat, Real.log_exp, hright]; norm_num⟩

end PotentialSpecSeq
end Papers.arxiv_2504_15750
