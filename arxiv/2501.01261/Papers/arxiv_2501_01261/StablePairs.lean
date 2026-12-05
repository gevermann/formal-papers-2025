module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Anastasiia Lianha,
   "On stable pairs of Hahn and extremal sections of separately continuous functions on the
   products with a scattered multiplier", arXiv:2501.01261, https://arxiv.org/abs/2501.01261v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Semicontinuity.KatetovTong
public import Papers.arxiv_2501_01261.Defs

import Mathlib.Topology.Separation.PerfectlyNormal
import Mathlib.Topology.TietzeExtension

/-!
# Characterization of Stable Pairs of Hahn

This module formalizes Section 2 of Maslyuchenko and Lianha
(`arXiv:2501.01261`), establishing:
1. Extremal sections $(\wedge_f, \vee_f)$ of a separately continuous function
   $f : X \to Y \to \overline{\mathbb{R}}$ with compact countable $Y$ form a stable pair of Hahn;
2. Continuous extension with prescribed countable-pair bounds from a functionally closed subset;
3. Continuous extension with prescribed pair-of-Hahn bounds from a closed subset of a perfectly
   normal space;
4. Equivalence of being a stable pair of Hahn with being a countable pair of Hahn of the first
   stable Baire class (and, on normal spaces, with being a pair of Hahn of the first stable Baire
   class or a $\sigma$-continuous pair of Hahn).

## Main declarations

- `Papers.arxiv_2501_01261.isStablePairOfHahn_of_compactSpace_countable`: extremal sections of
  separately continuous functions with compact countable second factor form a stable pair of Hahn.
- `Papers.arxiv_2501_01261.exists_continuous_ereal_eq_on_of_isFunctionallyClosed`: Tietze-type
  extension with countable pair of Hahn bounds from a functionally closed subset.
- `Papers.arxiv_2501_01261.exists_continuous_ereal_eq_on_of_perfectlyNormalSpace`: continuous
  extension with pair of Hahn bounds from a closed subset of a perfectly normal space.
- `Papers.arxiv_2501_01261.isStablePairOfHahn_tfae`,
  `Papers.arxiv_2501_01261.isStablePairOfHahn_tfae_normal`: characterizations of stable pairs
  of Hahn in terms of the first stable Baire class and $\sigma$-continuity.

## Source correspondence

- `main.tex` (`arXiv:2501.01261`), Section 2 (lines 165–311):
  - Theorem `\label{t1}` (lines 171–179): `isStablePairOfHahn_of_compactSpace_countable`
  - Proposition `\label{t2}` (lines 187–256):
    `exists_continuous_ereal_eq_on_of_isFunctionallyClosed`
  - Corollary `\label{l6}` (lines 259–263):
    `exists_continuous_ereal_eq_on_of_perfectlyNormalSpace`
  - Proposition (lines 268–309): `isStablePairOfHahn_tfae`, `isStablePairOfHahn_tfae_normal`

## Formalization Notes

None.
-/

public section

open Filter Function PaperLib.Topology Set Topology

namespace Papers.arxiv_2501_01261

section CompactCountableExtremal

/-- For a separately continuous function $f : X \to Y \to \overline{\mathbb{R}}$ where $Y$ is a
compact countable topological space, the extremal sections $(\wedge_f, \vee_f)$ form a stable pair
of Hahn on $X$. -/
theorem isStablePairOfHahn_of_compactSpace_countable
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [Countable Y] [Nonempty Y]
    {f : X → Y → EReal} (hf : IsSeparatelyContinuous f) :
    IsStablePairOfHahn (minSection f) (maxSection f) := by
  rw [isStablePairOfHahn_iff_unit]
  let fUnit : X → Y → Icc (0 : ℝ) 1 := fun x y ↦ erealHomeomorphUnit (f x y)
  have hmin : (fun x ↦ erealHomeomorphUnit (minSection f x)) = minSectionUnit fUnit := by
    ext x
    rw [erealHomeomorphUnit_apply, erealOrderIsoUnit_minSection]
    rfl
  have hmax : (fun x ↦ erealHomeomorphUnit (maxSection f x)) = maxSectionUnit fUnit := by
    ext x
    rw [erealHomeomorphUnit_apply, erealOrderIsoUnit_maxSection]
    rfl
  rw [hmin, hmax]
  obtain ⟨y, hy⟩ := exists_surjective_nat Y
  let u : ℕ → C(X, Icc (0 : ℝ) 1) := fun n ↦
    ⟨fun x ↦ fUnit x (y n), erealHomeomorphUnit.continuous.comp (hf.continuous_left (y n))⟩
  refine ⟨u, fun x ↦ ?_⟩
  have hf_right : Continuous (fun y' : Y ↦ fUnit x y') :=
    erealHomeomorphUnit.continuous.comp (hf.continuous_right x)
  refine ⟨fun n ↦ ⟨iInf_le (fUnit x) (y n), le_iSup (fUnit x) (y n)⟩, ?_, ?_⟩
  · obtain ⟨yMin, _, hyMin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hf_right.continuousOn
    obtain ⟨n, rfl⟩ := hy yMin
    refine ⟨n, le_antisymm ?_ (iInf_le (fUnit x) (y n))⟩
    exact le_iInf fun y' ↦ hyMin (mem_univ y')
  · obtain ⟨yMax, _, hyMax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_right.continuousOn
    obtain ⟨m, rfl⟩ := hy yMax
    refine ⟨m, le_antisymm (le_iSup (fUnit x) (y m)) ?_⟩
    exact iSup_le fun y' ↦ hyMax (mem_univ y')

end CompactCountableExtremal

section FunctionallyClosedExtension

private def clampUnit (t : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨min 1 (max 0 t), ⟨le_min zero_le_one (le_max_left 0 t), min_le_left 1 _⟩⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _

private lemma clampUnit_monotone : Monotone clampUnit := by
  intro a b hab
  exact Subtype.coe_le_coe.mp (min_le_min_left 1 (max_le_max_left 0 hab))

private lemma clampUnit_coe_of_mem (y : Icc (0 : ℝ) 1) : clampUnit (y : ℝ) = y := by
  ext
  simp [clampUnit, max_eq_right y.2.1, min_eq_right y.2.2]

private lemma clampUnit_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    clampUnit t = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
  ext
  simp [clampUnit, max_eq_left ht]

private lemma clampUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    clampUnit t = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
  ext
  have h0 : 0 ≤ t := zero_le_one.trans ht
  simp [clampUnit, max_eq_right h0, min_eq_left ht]

private lemma iInf_max_eq_of_ge {α : Type*} [Nonempty α] (a : α → ℝ) {b c : ℝ}
    (hinf : (⨅ i, a i) = b) (hbc : b ≤ c) :
    (⨅ i, max (a i) c) = c := by
  have hbelow' : BddBelow (range fun i ↦ max (a i) c) :=
    ⟨c, by rintro _ ⟨i, rfl⟩; exact le_max_right _ _⟩
  refine le_antisymm ?_ (le_ciInf fun i ↦ le_max_right _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : (⨅ i, a i) < c + ε := by linarith
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hlt
  have hmax : max (a k) c ≤ c + ε := max_le hk.le (by linarith)
  exact (ciInf_le hbelow' k).trans hmax

private lemma iSup_min_eq_of_le {α : Type*} [Nonempty α] (a : α → ℝ) {b c : ℝ}
    (hsup : (⨆ i, a i) = b) (hcb : c ≤ b) :
    (⨆ i, min (a i) c) = c := by
  have habove' : BddAbove (range fun i ↦ min (a i) c) :=
    ⟨c, by rintro _ ⟨i, rfl⟩; exact min_le_right _ _⟩
  refine le_antisymm (ciSup_le fun i ↦ min_le_right _ _) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : c - ε < ⨆ i, a i := by linarith
  obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hlt
  have hmin : c - ε ≤ min (a k) c := le_min hk.le (by linarith)
  have hle_sup := hmin.trans (le_ciSup habove' k)
  linarith

/-- Tietze-type continuous extension with prescribed countable pair of Hahn bounds from a
functionally closed subset $A \subseteq X$. -/
theorem exists_continuous_ereal_eq_on_of_isFunctionallyClosed
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsFunctionallyClosed A)
    {g h : X → EReal} (hgh : IsCountablePairOfHahn g h)
    (f₀ : C(X, EReal)) (hf₀ : ∀ x ∈ A, g x ≤ f₀ x ∧ f₀ x ≤ h x) :
    ∃ f : C(X, EReal), (∀ x ∈ A, f x = f₀ x) ∧ g ≤ f ∧ f ≤ h := by
  rcases hgh with ⟨hle, ⟨gSeq, hgSeq_anti, hgSeq_inf⟩, ⟨hSeq, hhSeq_mono, hhSeq_sup⟩⟩
  obtain ⟨φ, hφ⟩ := hA
  let eH := erealHomeomorphUnit
  let eO := erealOrderIsoUnit
  let g' : X → Icc (0 : ℝ) 1 := fun x ↦ eH (g x)
  let h' : X → Icc (0 : ℝ) 1 := fun x ↦ eH (h x)
  let f₀' : C(X, Icc (0 : ℝ) 1) := ⟨fun x ↦ eH (f₀ x), eH.continuous.comp f₀.continuous⟩
  let g'Seq : ℕ → C(X, Icc (0 : ℝ) 1) := fun n ↦
    ⟨fun x ↦ eH (gSeq n x), eH.continuous.comp (gSeq n).continuous⟩
  let h'Seq : ℕ → C(X, Icc (0 : ℝ) 1) := fun n ↦
    ⟨fun x ↦ eH (hSeq n x), eH.continuous.comp (hSeq n).continuous⟩
  have hg'Seq_anti : Antitone g'Seq := fun m n hmn x ↦ eO.monotone (hgSeq_anti hmn x)
  have hh'Seq_mono : Monotone h'Seq := fun m n hmn x ↦ eO.monotone (hhSeq_mono hmn x)
  have hg'Seq_inf : ∀ x, (⨅ n, g'Seq n x) = g' x := by
    intro x
    change (⨅ n, eO (gSeq n x)) = eO (g x)
    rw [← eO.map_iInf, hgSeq_inf x]
  have hh'Seq_sup : ∀ x, (⨆ n, h'Seq n x) = h' x := by
    intro x
    change (⨆ n, eO (hSeq n x)) = eO (h x)
    rw [← eO.map_iSup, hhSeq_sup x]
  let u : ℕ → C(X, Icc (0 : ℝ) 1) := fun n ↦
    ⟨fun x ↦ max (g'Seq n x) (clampUnit ((f₀' x : ℝ) - (n : ℝ) * (φ x : ℝ))),
      (g'Seq n).continuous.max
        (continuous_clampUnit.comp
          ((continuous_subtype_val.comp f₀'.continuous).sub
            (continuous_const.mul (continuous_subtype_val.comp φ.continuous))))⟩
  let v : ℕ → C(X, Icc (0 : ℝ) 1) := fun n ↦
    ⟨fun x ↦ min (h'Seq n x) (clampUnit ((f₀' x : ℝ) + (n : ℝ) * (φ x : ℝ))),
      (h'Seq n).continuous.min
        (continuous_clampUnit.comp
          ((continuous_subtype_val.comp f₀'.continuous).add
            (continuous_const.mul (continuous_subtype_val.comp φ.continuous))))⟩
  have hu_anti : Antitone u := by
    intro m n hmn x
    have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hsub : (f₀' x : ℝ) - (n : ℝ) * (φ x : ℝ) ≤ (f₀' x : ℝ) - (m : ℝ) * (φ x : ℝ) := by
      nlinarith [(φ x).2.1]
    exact max_le_max (hg'Seq_anti hmn x) (clampUnit_monotone hsub)
  have hv_mono : Monotone v := by
    intro m n hmn x
    have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hadd : (f₀' x : ℝ) + (m : ℝ) * (φ x : ℝ) ≤ (f₀' x : ℝ) + (n : ℝ) * (φ x : ℝ) := by
      nlinarith [(φ x).2.1]
    exact min_le_min (hh'Seq_mono hmn x) (clampUnit_monotone hadd)
  have hmap_inf : ∀ (w : ℕ → Icc (0 : ℝ) 1), ((⨅ n, w n : Icc (0 : ℝ) 1) : ℝ) = ⨅ n, (w n : ℝ) :=
    fun w ↦ Monotone.map_ciInf_of_continuousAt (f := Subtype.val)
      continuous_subtype_val.continuousAt (fun _ _ hxy ↦ hxy) (OrderBot.bddBelow _)
  have hmap_sup : ∀ (w : ℕ → Icc (0 : ℝ) 1), ((⨆ n, w n : Icc (0 : ℝ) 1) : ℝ) = ⨆ n, (w n : ℝ) :=
    fun w ↦ Monotone.map_ciSup_of_continuousAt (f := Subtype.val)
      continuous_subtype_val.continuousAt (fun _ _ hxy ↦ hxy) (OrderTop.bddAbove _)
  have hu_inf_A : ∀ x ∈ A, (⨅ n, u n x) = f₀' x := by
    intro x hxA
    have hφx : (φ x : ℝ) = 0 := by
      rw [hφ] at hxA
      exact hxA
    have hu_eq : ∀ n, u n x = max (g'Seq n x) (f₀' x) := by
      intro n
      simp [u, hφx, clampUnit_coe_of_mem]
    ext
    rw [hmap_inf]
    simp_rw [hu_eq]
    have hg_inf_R : (⨅ n, (g'Seq n x : ℝ)) = (g' x : ℝ) := by
      rw [← hmap_inf, hg'Seq_inf x]
    exact iInf_max_eq_of_ge (fun n ↦ (g'Seq n x : ℝ))
      hg_inf_R (eO.monotone (hf₀ x hxA).1)
  have hv_sup_A : ∀ x ∈ A, (⨆ n, v n x) = f₀' x := by
    intro x hxA
    have hφx : (φ x : ℝ) = 0 := by
      rw [hφ] at hxA
      exact hxA
    have hv_eq : ∀ n, v n x = min (h'Seq n x) (f₀' x) := by
      intro n
      simp [v, hφx, clampUnit_coe_of_mem]
    ext
    rw [hmap_sup]
    simp_rw [hv_eq]
    have hh_sup_R : (⨆ n, (h'Seq n x : ℝ)) = (h' x : ℝ) := by
      rw [← hmap_sup, hh'Seq_sup x]
    exact iSup_min_eq_of_le (fun n ↦ (h'Seq n x : ℝ))
      hh_sup_R (eO.monotone (hf₀ x hxA).2)
  have hu_inf_notA : ∀ x ∉ A, (⨅ n, u n x) = g' x := by
    intro x hxA
    have hφ_ne : (φ x : ℝ) ≠ 0 := by
      intro h0
      exact hxA (hφ ▸ h0)
    have hφ_pos : 0 < (φ x : ℝ) := lt_of_le_of_ne (φ x).2.1 (Ne.symm hφ_ne)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (φ x : ℝ))
    have hN1 : 1 < (N : ℝ) * (φ x : ℝ) := (div_lt_iff₀ hφ_pos).mp hN
    have hu_tail : ∀ n ≥ N, u n x = g'Seq n x := by
      intro n hn
      have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hnonpos : (f₀' x : ℝ) - (n : ℝ) * (φ x : ℝ) ≤ 0 := by
        nlinarith [(f₀' x).2.2]
      ext
      simp [u, clampUnit_of_nonpos hnonpos]
    refine le_antisymm ?_ (le_iInf fun n ↦ (hg'Seq_inf x ▸ iInf_le (fun k ↦ g'Seq k x) n).trans
      (le_max_left _ _))
    rw [← hg'Seq_inf x]
    refine le_iInf fun k ↦ ?_
    have hk_le : g'Seq (N + k) x ≤ g'Seq k x := hg'Seq_anti (Nat.le_add_left k N) x
    have hu_le : (⨅ n, u n x) ≤ u (N + k) x := iInf_le (fun n ↦ u n x) (N + k)
    rw [hu_tail (N + k) (Nat.le_add_right N k)] at hu_le
    exact hu_le.trans hk_le
  have hv_sup_notA : ∀ x ∉ A, (⨆ n, v n x) = h' x := by
    intro x hxA
    have hφ_ne : (φ x : ℝ) ≠ 0 := by
      intro h0
      exact hxA (hφ ▸ h0)
    have hφ_pos : 0 < (φ x : ℝ) := lt_of_le_of_ne (φ x).2.1 (Ne.symm hφ_ne)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (φ x : ℝ))
    have hN1 : 1 < (N : ℝ) * (φ x : ℝ) := (div_lt_iff₀ hφ_pos).mp hN
    have hv_tail : ∀ n ≥ N, v n x = h'Seq n x := by
      intro n hn
      have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hone_le : 1 ≤ (f₀' x : ℝ) + (n : ℝ) * (φ x : ℝ) := by
        nlinarith [(f₀' x).2.1]
      ext
      simp [v, clampUnit_of_one_le hone_le, (h'Seq n x).2.2]
    refine le_antisymm (iSup_le fun n ↦ (min_le_left _ _).trans
      (hh'Seq_sup x ▸ le_iSup (fun k ↦ h'Seq k x) n)) ?_
    rw [← hh'Seq_sup x]
    refine iSup_le fun k ↦ ?_
    have hk_le : h'Seq k x ≤ h'Seq (N + k) x := hh'Seq_mono (Nat.le_add_left k N) x
    have hv_le : v (N + k) x ≤ ⨆ n, v n x := le_iSup (fun n ↦ v n x) (N + k)
    rw [hv_tail (N + k) (Nat.le_add_right N k)] at hv_le
    exact hk_le.trans hv_le
  have hle_uv : ∀ x, (⨅ n, u n x) ≤ ⨆ n, v n x := by
    intro x
    by_cases hxA : x ∈ A
    · rw [hu_inf_A x hxA, hv_sup_A x hxA]
    · rw [hu_inf_notA x hxA, hv_sup_notA x hxA]
      exact eO.monotone (hle x)
  obtain ⟨f', hf'⟩ := exists_continuous_Icc_between_of_antitone_monotone u v hu_anti hv_mono hle_uv
  refine ⟨⟨fun x ↦ eH.symm (f' x), eH.symm.continuous.comp f'.continuous⟩, ?_, ?_, ?_⟩
  · intro x hxA
    have hf'_eq : f' x = f₀' x :=
      le_antisymm (hv_sup_A x hxA ▸ (hf' x).2) (hu_inf_A x hxA ▸ (hf' x).1)
    simp [hf'_eq, f₀', eH]
  · intro x
    have hg'_le : g' x ≤ f' x :=
      (le_iInf fun n ↦ (hg'Seq_inf x ▸ iInf_le (fun k ↦ g'Seq k x) n).trans
        (le_max_left _ _)).trans (hf' x).1
    have hmon := eO.symm.monotone hg'_le
    simpa [g', eO, eH] using hmon
  · intro x
    have hf'_le : f' x ≤ h' x :=
      (hf' x).2.trans (iSup_le fun n ↦ (min_le_left _ _).trans
        (hh'Seq_sup x ▸ le_iSup (fun k ↦ h'Seq k x) n))
    have hmon := eO.symm.monotone hf'_le
    simpa [h', eO, eH] using hmon

end FunctionallyClosedExtension

section PerfectlyNormalExtension

private lemma isCountablePairOfHahn_of_perfectlyNormalSpace
    {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    {g h : X → EReal} (hgh : IsPairOfHahn g h) :
    IsCountablePairOfHahn g h := by
  rcases hgh with ⟨hle, hg_usc, hh_lsc⟩
  let eH := erealHomeomorphUnit
  let eO := erealOrderIsoUnit
  let gUnit : X → Icc (0 : ℝ) 1 := fun x ↦ eH (g x)
  let hUnit : X → Icc (0 : ℝ) 1 := fun x ↦ eH (h x)
  have hgUnit : UpperSemicontinuous gUnit :=
    eH.continuous.comp_upperSemicontinuous hg_usc (fun _ _ hxy ↦ eO.monotone hxy)
  have hhUnit : LowerSemicontinuous hUnit :=
    eH.continuous.comp_lowerSemicontinuous hh_lsc (fun _ _ hxy ↦ eO.monotone hxy)
  obtain ⟨uUnit, huUnit_anti, huUnit_inf⟩ := hgUnit.exists_antitone_continuous_iInf_eq
  obtain ⟨vUnit, hvUnit_mono, hvUnit_sup⟩ := hhUnit.exists_monotone_continuous_iSup_eq
  let u : ℕ → C(X, EReal) := fun n ↦
    ⟨fun x ↦ eH.symm (uUnit n x), eH.symm.continuous.comp (uUnit n).continuous⟩
  let v : ℕ → C(X, EReal) := fun n ↦
    ⟨fun x ↦ eH.symm (vUnit n x), eH.symm.continuous.comp (vUnit n).continuous⟩
  refine ⟨hle, ⟨u, fun m n hmn x ↦ eO.symm.monotone (huUnit_anti hmn x), fun x ↦ ?_⟩,
    ⟨v, fun m n hmn x ↦ eO.symm.monotone (hvUnit_mono hmn x), fun x ↦ ?_⟩⟩
  · change (⨅ n, eO.symm (uUnit n x)) = g x
    rw [← eO.symm.map_iInf, huUnit_inf x]
    exact eO.symm_apply_apply (g x)
  · change (⨆ n, eO.symm (vUnit n x)) = h x
    rw [← eO.symm.map_iSup, hvUnit_sup x]
    exact eO.symm_apply_apply (h x)

/-- Continuous extension with prescribed pair-of-Hahn bounds from a closed subset of a perfectly
normal space. -/
theorem exists_continuous_ereal_eq_on_of_perfectlyNormalSpace
    {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    {A : Set X} (hAc : IsClosed A)
    {g h : X → EReal} (hgh : IsPairOfHahn g h)
    (f₀ : C(A, EReal)) (hf₀ : ∀ x : A, g x ≤ f₀ x ∧ f₀ x ≤ h x) :
    ∃ f : C(X, EReal), (∀ x : A, f x = f₀ x) ∧ g ≤ f ∧ f ≤ h := by
  let eO := EReal.orderIsoIccNegOneOne
  let eH := EReal.homeomorphIccNegOneOne
  let f₀R : C(A, ℝ) :=
    ⟨fun x ↦ (eO (f₀ x) : ℝ), continuous_subtype_val.comp (eH.continuous.comp f₀.continuous)⟩
  obtain ⟨f₁R, hf₁R⟩ := ContinuousMap.exists_restrict_eq hAc f₀R
  let clampNegOneOne (t : ℝ) : Icc (-1 : ℝ) 1 :=
    ⟨max (-1) (min 1 t), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clampNegOneOne :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let f₁ : C(X, EReal) :=
    ⟨fun x ↦ eH.symm (clampNegOneOne (f₁R x)),
      eH.symm.continuous.comp (hclamp_cont.comp f₁R.continuous)⟩
  have hf₁_eq : ∀ x : A, f₁ x = f₀ x := by
    intro x
    have hx : f₁R x = (eO (f₀ x) : ℝ) := DFunLike.congr_fun hf₁R x
    have hcl : clampNegOneOne (f₁R x) = eO (f₀ x) := by
      ext
      simp [clampNegOneOne, hx, max_eq_right (eO (f₀ x)).2.1, min_eq_right (eO (f₀ x)).2.2]
    change eO.symm (clampNegOneOne (f₁R x)) = f₀ x
    rw [hcl, eO.symm_apply_apply]
  have hgh_cnt : IsCountablePairOfHahn g h := isCountablePairOfHahn_of_perfectlyNormalSpace hgh
  obtain ⟨f, hfA, hgf, hfh⟩ :=
    exists_continuous_ereal_eq_on_of_isFunctionallyClosed (IsClosed.isFunctionallyClosed hAc)
      hgh_cnt f₁
      (fun x hxA ↦ by
        rw [hf₁_eq ⟨x, hxA⟩]
        exact hf₀ ⟨x, hxA⟩)
  exact ⟨f, fun x ↦ (hfA x.1 x.2).trans (hf₁_eq x), hgf, hfh⟩

end PerfectlyNormalExtension

section StablePairCharacterizations

variable {X : Type*} [TopologicalSpace X]

private noncomputable def runningMinCont : (ℕ → C(X, EReal)) → ℕ → C(X, EReal)
  | u, 0 => u 0
  | u, n + 1 =>
    ⟨fun x ↦ min (runningMinCont u n x) (u (n + 1) x),
      (runningMinCont u n).continuous.min (u (n + 1)).continuous⟩

private lemma runningMinCont_le_apply (u : ℕ → C(X, EReal)) {k n : ℕ} (hkn : k ≤ n) (x : X) :
    runningMinCont u n x ≤ u k x := by
  induction n, hkn using Nat.le_induction with
  | base => cases k <;> simp [runningMinCont]
  | succ n _ ih =>
    simp only [runningMinCont, ContinuousMap.coe_mk]
    exact (min_le_left _ _).trans ih

private lemma le_runningMinCont (u : ℕ → C(X, EReal)) {x : X} {y : EReal}
    (hy : ∀ k, y ≤ u k x) (n : ℕ) : y ≤ runningMinCont u n x := by
  induction n with
  | zero => exact hy 0
  | succ n ih =>
    simp only [runningMinCont, ContinuousMap.coe_mk]
    exact le_min ih (hy (n + 1))

private noncomputable def runningMaxCont : (ℕ → C(X, EReal)) → ℕ → C(X, EReal)
  | u, 0 => u 0
  | u, n + 1 =>
    ⟨fun x ↦ max (runningMaxCont u n x) (u (n + 1) x),
      (runningMaxCont u n).continuous.max (u (n + 1)).continuous⟩

private lemma apply_le_runningMaxCont (u : ℕ → C(X, EReal)) {k n : ℕ} (hkn : k ≤ n) (x : X) :
    u k x ≤ runningMaxCont u n x := by
  induction n, hkn using Nat.le_induction with
  | base => cases k <;> simp [runningMaxCont]
  | succ n _ ih =>
    simp only [runningMaxCont, ContinuousMap.coe_mk]
    exact ih.trans (le_max_left _ _)

private lemma runningMaxCont_le (u : ℕ → C(X, EReal)) {x : X} {y : EReal}
    (hy : ∀ k, u k x ≤ y) (n : ℕ) : runningMaxCont u n x ≤ y := by
  induction n with
  | zero => exact hy 0
  | succ n ih =>
    simp only [runningMaxCont, ContinuousMap.coe_mk]
    exact max_le ih (hy (n + 1))

private lemma isStablePairOfHahn_imp_firstStableBaire
    {g h : X → EReal} (hgh : IsStablePairOfHahn g h) :
    IsCountablePairOfHahn g h ∧ IsFirstStableBaireClass g ∧ IsFirstStableBaireClass h := by
  refine ⟨hgh.isCountablePairOfHahn, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hgh
    refine ⟨runningMinCont u, fun x ↦ ?_⟩
    obtain ⟨nx, hnx⟩ := (hu x).2.1
    refine ⟨nx, fun k hk ↦ le_antisymm ?_ (le_runningMinCont u (fun m ↦ ((hu x).1 m).1) k)⟩
    exact (runningMinCont_le_apply u hk x).trans hnx.le
  · obtain ⟨u, hu⟩ := hgh
    refine ⟨runningMaxCont u, fun x ↦ ?_⟩
    obtain ⟨mx, hmx⟩ := (hu x).2.2
    refine ⟨mx, fun k hk ↦ le_antisymm (runningMaxCont_le u (fun m ↦ ((hu x).1 m).2) k) ?_⟩
    exact hmx.ge.trans (apply_le_runningMaxCont u hk x)

private def stabilizationSet (u : ℕ → C(X, EReal)) (n : ℕ) : Set X :=
  ⋂ m : ℕ, {x : X | u (n + m) x = u n x}

private lemma isFunctionallyClosed_stabilizationSet (u : ℕ → C(X, EReal)) (n : ℕ) :
    IsFunctionallyClosed (stabilizationSet u n) := by
  refine IsFunctionallyClosed.iInter_nat fun m ↦ ?_
  let d : C(X, ℝ) :=
    ⟨fun x ↦ (erealHomeomorphUnit (u (n + m) x) : ℝ) - (erealHomeomorphUnit (u n x) : ℝ),
      (continuous_subtype_val.comp (erealHomeomorphUnit.continuous.comp (u (n + m)).continuous)).sub
        (continuous_subtype_val.comp (erealHomeomorphUnit.continuous.comp (u n).continuous))⟩
  refine isFunctionallyClosed_of_continuous_real d ?_
  ext x
  simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, d, ContinuousMap.coe_mk,
    sub_eq_zero]
  exact ⟨fun h ↦ by simp [h], fun h ↦ erealHomeomorphUnit.injective (Subtype.val_injective h)⟩

private lemma isClosed_stabilizationSet (u : ℕ → C(X, EReal)) (n : ℕ) :
    IsClosed (stabilizationSet u n) :=
  (isFunctionallyClosed_stabilizationSet u n).isClosed

private lemma iUnion_stabilizationSet_eq_univ {u : ℕ → C(X, EReal)} {g : X → EReal}
    (hu : TendstoStably (fun n x ↦ u n x) g) :
    (⋃ n : ℕ, stabilizationSet u n) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, stabilizationSet, mem_iInter, Set.mem_ofPred_eq]
  obtain ⟨N, hN⟩ := hu x
  exact ⟨N, fun m ↦ (hN (N + m) (Nat.le_add_right N m)).trans (hN N le_rfl).symm⟩

private lemma apply_eq_of_mem_stabilizationSet {u : ℕ → C(X, EReal)} {g : X → EReal}
    (hu : TendstoStably (fun n x ↦ u n x) g) {n : ℕ} {x : X} (hx : x ∈ stabilizationSet u n) :
    u n x = g x := by
  obtain ⟨N, hN⟩ := hu x
  have h1 : u (n + N) x = u n x := mem_iInter.mp hx N
  have h2 : u (n + N) x = g x := hN (n + N) (Nat.le_add_left N n)
  exact h1.symm.trans h2

private lemma isStablePairOfHahn_of_countable_and_firstStableBaire
    {g h : X → EReal} (hgh : IsCountablePairOfHahn g h)
    (hg : IsFirstStableBaireClass g) (hh : IsFirstStableBaireClass h) :
    IsStablePairOfHahn g h := by
  have hle : g ≤ h := hgh.1
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv⟩ := hh
  let A : ℕ → Set X := stabilizationSet u
  let B : ℕ → Set X := stabilizationSet v
  have hw_even_ex : ∀ n : ℕ, ∃ w : C(X, EReal),
      (∀ x ∈ A n, w x = u n x) ∧ g ≤ w ∧ w ≤ h := fun n ↦
    exists_continuous_ereal_eq_on_of_isFunctionallyClosed
      (isFunctionallyClosed_stabilizationSet u n) hgh (u n)
      (fun x hx ↦ by
        have hux : u n x = g x := apply_eq_of_mem_stabilizationSet hu hx
        exact ⟨hux.ge, hux.le.trans (hle x)⟩)
  have hw_odd_ex : ∀ n : ℕ, ∃ w : C(X, EReal),
      (∀ x ∈ B n, w x = v n x) ∧ g ≤ w ∧ w ≤ h := fun n ↦
    exists_continuous_ereal_eq_on_of_isFunctionallyClosed
      (isFunctionallyClosed_stabilizationSet v n) hgh (v n)
      (fun x hx ↦ by
        have hvx : v n x = h x := apply_eq_of_mem_stabilizationSet hv hx
        exact ⟨(hle x).trans hvx.ge, hvx.le⟩)
  choose wEven hwEven_eq hwEven_ge hwEven_le using hw_even_ex
  choose wOdd hwOdd_eq hwOdd_ge hwOdd_le using hw_odd_ex
  let w : ℕ → C(X, EReal) := fun k ↦ if k % 2 = 0 then wEven (k / 2) else wOdd (k / 2)
  refine ⟨w, fun x ↦ ?_⟩
  have hbounds : ∀ k : ℕ, g x ≤ w k x ∧ w k x ≤ h x := by
    intro k
    dsimp [w]
    split_ifs
    · exact ⟨hwEven_ge (k / 2) x, hwEven_le (k / 2) x⟩
    · exact ⟨hwOdd_ge (k / 2) x, hwOdd_le (k / 2) x⟩
  have hmin_ex : ∃ n : ℕ, w n x = g x := by
    have hxA : x ∈ ⋃ n : ℕ, A n := (iUnion_stabilizationSet_eq_univ hu).symm ▸ mem_univ x
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxA
    refine ⟨2 * n, ?_⟩
    have hmod : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
    have hdiv : (2 * n) / 2 = n := Nat.mul_div_right n (by norm_num)
    simp only [w, hmod, ↓reduceIte, hdiv]
    exact (hwEven_eq n x hxn).trans (apply_eq_of_mem_stabilizationSet hu hxn)
  have hmax_ex : ∃ m : ℕ, w m x = h x := by
    have hxB : x ∈ ⋃ m : ℕ, B m := (iUnion_stabilizationSet_eq_univ hv).symm ▸ mem_univ x
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hxB
    refine ⟨2 * m + 1, ?_⟩
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [w, hmod, ↓reduceIte, hdiv]
    exact (hwOdd_eq m x hxm).trans (apply_eq_of_mem_stabilizationSet hv hxm)
  exact ⟨hbounds, hmin_ex, hmax_ex⟩

private lemma isFirstStableBaireClass_imp_isSigmaContinuous
    {g : X → EReal} (hg : IsFirstStableBaireClass g) :
    IsSigmaContinuous g := by
  obtain ⟨u, hu⟩ := hg
  refine ⟨stabilizationSet u, isClosed_stabilizationSet u,
    iUnion_stabilizationSet_eq_univ hu, fun n ↦ ?_⟩
  exact (u n).continuous.continuousOn.congr fun x hx ↦
    (apply_eq_of_mem_stabilizationSet hu hx).symm

private def cumUnion (F : ℕ → Set X) : ℕ → Set X
  | 0 => F 0
  | n + 1 => cumUnion F n ∪ F (n + 1)

omit [TopologicalSpace X] in
private lemma cumUnion_mono (F : ℕ → Set X) : Monotone (cumUnion F) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  simp only [cumUnion]
  exact subset_union_left

omit [TopologicalSpace X] in
private lemma subset_cumUnion (F : ℕ → Set X) (n : ℕ) : F n ⊆ cumUnion F n := by
  cases n with
  | zero => exact Subset.rfl
  | succ n =>
    simp only [cumUnion]
    exact subset_union_right

private lemma isClosed_cumUnion {F : ℕ → Set X} (hF : ∀ n, IsClosed (F n)) (n : ℕ) :
    IsClosed (cumUnion F n) := by
  induction n with
  | zero => exact hF 0
  | succ n ih =>
    simp only [cumUnion]
    exact ih.union (hF (n + 1))

private lemma continuousOn_cumUnion {g : X → EReal} {F : ℕ → Set X}
    (hF : ∀ n, IsClosed (F n)) (hg : ∀ n, ContinuousOn g (F n)) (n : ℕ) :
    ContinuousOn g (cumUnion F n) := by
  induction n with
  | zero => exact hg 0
  | succ n ih =>
    simp only [cumUnion]
    exact ih.union_of_isClosed (hg (n + 1)) (isClosed_cumUnion hF n) (hF (n + 1))

private lemma isSigmaContinuous_imp_isFirstStableBaireClass [NormalSpace X]
    {g : X → EReal} (hg : IsSigmaContinuous g) :
    IsFirstStableBaireClass g := by
  obtain ⟨F, hF_closed, hF_union, hF_cont⟩ := hg
  let eO := EReal.orderIsoIccNegOneOne
  let eH := EReal.homeomorphIccNegOneOne
  let clampNegOneOne (t : ℝ) : Icc (-1 : ℝ) 1 :=
    ⟨max (-1) (min 1 t), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clampNegOneOne :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let K : ℕ → Set X := cumUnion F
  have hK_ext : ∀ n : ℕ, ∃ u : C(X, EReal), ∀ x ∈ K n, u x = g x := by
    intro n
    let gn : C(K n, ℝ) :=
      ⟨fun x ↦ (eO (g x) : ℝ),
        continuous_subtype_val.comp
          (eH.continuous.comp (continuousOn_cumUnion hF_closed hF_cont n).domRestrict)⟩
    obtain ⟨unR, hunR⟩ := ContinuousMap.exists_restrict_eq (isClosed_cumUnion hF_closed n) gn
    refine ⟨⟨fun x ↦ eH.symm (clampNegOneOne (unR x)),
      eH.symm.continuous.comp (hclamp_cont.comp unR.continuous)⟩, ?_⟩
    intro x hxK
    have h1 : unR (⟨x, hxK⟩ : K n) = (eO (g x) : ℝ) := DFunLike.congr_fun hunR ⟨x, hxK⟩
    have hcl : clampNegOneOne (unR x) = eO (g x) := by
      ext
      simp [clampNegOneOne, h1, max_eq_right (eO (g x)).2.1, min_eq_right (eO (g x)).2.2]
    change eO.symm (clampNegOneOne (unR x)) = g x
    rw [hcl, eO.symm_apply_apply]
  choose u hu_eq using hK_ext
  refine ⟨u, fun x ↦ ?_⟩
  have hxF : x ∈ ⋃ n : ℕ, F n := hF_union.symm ▸ mem_univ x
  obtain ⟨N, hxFN⟩ := mem_iUnion.mp hxF
  have hxKN : x ∈ K N := subset_cumUnion F N hxFN
  exact ⟨N, fun k hk ↦ hu_eq k x (cumUnion_mono F hk hxKN)⟩

private lemma lowerSemicontinuous_ite_stabilization
    {g h : X → EReal} (hle : g ≤ h) (hh : LowerSemicontinuous h)
    {u : ℕ → C(X, EReal)} (hu : TendstoStably (fun n x ↦ u n x) g) (n : ℕ)
    [DecidablePred (· ∈ stabilizationSet u n)] :
    LowerSemicontinuous (fun x ↦ if x ∈ stabilizationSet u n then u n x else h x) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have heq :
      ((fun x ↦ if x ∈ stabilizationSet u n then u n x else h x) ⁻¹' Ioi c) =
        ({x : X | c < u n x} ∩ {x : X | c < h x}) ∪
          ({x : X | c < h x} \ stabilizationSet u n) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_union, mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    by_cases hxA : x ∈ stabilizationSet u n
    · simp only [hxA, ↓reduceIte, not_true_eq_false, and_false, or_false, iff_self_and]
      intro hc
      have hux : u n x = g x := apply_eq_of_mem_stabilizationSet hu hxA
      exact hc.trans_le (hux ▸ hle x)
    · simp [hxA]
  rw [heq]
  have h1 : IsOpen {x : X | c < u n x} := (u n).continuous.isOpen_preimage (Ioi c) isOpen_Ioi
  have h2 : IsOpen {x : X | c < h x} := hh.isOpen_preimage c
  have h3 : IsClosed (stabilizationSet u n) := isClosed_stabilizationSet u n
  exact (h1.inter h2).union (h2.sdiff h3)

private lemma upperSemicontinuous_ite_stabilization
    {g h : X → EReal} (hle : g ≤ h) (hg : UpperSemicontinuous g)
    {v : ℕ → C(X, EReal)} (hv : TendstoStably (fun n x ↦ v n x) h) (n : ℕ)
    [DecidablePred (· ∈ stabilizationSet v n)] :
    UpperSemicontinuous (fun x ↦ if x ∈ stabilizationSet v n then v n x else g x) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  have heq :
      ((fun x ↦ if x ∈ stabilizationSet v n then v n x else g x) ⁻¹' Iio c) =
        ({x : X | v n x < c} ∩ {x : X | g x < c}) ∪
          ({x : X | g x < c} \ stabilizationSet v n) := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    by_cases hxB : x ∈ stabilizationSet v n
    · simp only [hxB, ↓reduceIte, not_true_eq_false, and_false, or_false, iff_self_and]
      intro hc
      have hvx : v n x = h x := apply_eq_of_mem_stabilizationSet hv hxB
      exact (hvx ▸ hle x).trans_lt hc
    · simp [hxB]
  rw [heq]
  have h1 : IsOpen {x : X | v n x < c} := (v n).continuous.isOpen_preimage (Iio c) isOpen_Iio
  have h2 : IsOpen {x : X | g x < c} := hg.isOpen_preimage c
  have h3 : IsClosed (stabilizationSet v n) := isClosed_stabilizationSet v n
  exact (h1.inter h2).union (h2.sdiff h3)

private lemma isCountablePairOfHahn_of_isPairOfHahn_and_firstStableBaire [NormalSpace X]
    {g h : X → EReal} (hgh : IsPairOfHahn g h)
    (hg : IsFirstStableBaireClass g) (hh : IsFirstStableBaireClass h) :
    IsCountablePairOfHahn g h := by
  classical
  rcases hgh with ⟨hle, hg_usc, hh_lsc⟩
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv⟩ := hh
  have hw_ex : ∀ n : ℕ, ∃ w : C(X, EReal),
      g ≤ w ∧ w ≤ fun x ↦ if x ∈ stabilizationSet u n then u n x else h x := fun n ↦
    exists_continuous_ereal_between_of_normalSpace g
      (fun x ↦ if x ∈ stabilizationSet u n then u n x else h x)
      hg_usc (lowerSemicontinuous_ite_stabilization hle hh_lsc hu n)
      (fun x ↦ by
        dsimp only
        split_ifs with hx
        · exact (apply_eq_of_mem_stabilizationSet hu hx).ge
        · exact hle x)
  have hz_ex : ∀ n : ℕ, ∃ z : C(X, EReal),
      (fun x ↦ if x ∈ stabilizationSet v n then v n x else g x) ≤ z ∧ z ≤ h := fun n ↦
    exists_continuous_ereal_between_of_normalSpace
      (fun x ↦ if x ∈ stabilizationSet v n then v n x else g x) h
      (upperSemicontinuous_ite_stabilization hle hg_usc hv n) hh_lsc
      (fun x ↦ by
        dsimp only
        split_ifs with hx
        · exact (apply_eq_of_mem_stabilizationSet hv hx).le
        · exact hle x)
  choose w hw_ge hw_le using hw_ex
  choose z hz_ge hz_le using hz_ex
  refine isCountablePairOfHahn_of_iInf_iSup hle w (fun x ↦ ?_) z (fun x ↦ ?_)
  · refine le_antisymm ?_ (le_iInf fun n ↦ hw_ge n x)
    have hxA : x ∈ ⋃ n : ℕ, stabilizationSet u n :=
      (iUnion_stabilizationSet_eq_univ hu).symm ▸ mem_univ x
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxA
    have hwn : w n x ≤ g x := by
      have h1 := hw_le n x
      simp only [hxn, ↓reduceIte] at h1
      exact h1.trans (apply_eq_of_mem_stabilizationSet hu hxn).le
    exact (iInf_le (fun k ↦ w k x) n).trans hwn
  · refine le_antisymm (iSup_le fun n ↦ hz_le n x) ?_
    have hxB : x ∈ ⋃ n : ℕ, stabilizationSet v n :=
      (iUnion_stabilizationSet_eq_univ hv).symm ▸ mem_univ x
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxB
    have hzn : h x ≤ z n x := by
      have h1 := hz_ge n x
      simp only [hxn, ↓reduceIte] at h1
      exact (apply_eq_of_mem_stabilizationSet hv hxn).ge.trans h1
    exact hzn.trans (le_iSup (fun k ↦ z k x) n)

/-- On an arbitrary topological space $X$, a pair $(g, h)$ is a stable pair of Hahn if and only
if $(g, h)$ is a countable pair of Hahn and both $g$ and $h$ belong to the first stable Baire
class. -/
theorem isStablePairOfHahn_tfae (g h : X → EReal) :
    IsStablePairOfHahn g h ↔
      IsCountablePairOfHahn g h ∧ IsFirstStableBaireClass g ∧ IsFirstStableBaireClass h :=
  ⟨isStablePairOfHahn_imp_firstStableBaire,
    fun ⟨hgh, hg, hh⟩ ↦ isStablePairOfHahn_of_countable_and_firstStableBaire hgh hg hh⟩

/-- On a normal topological space $X$, being a stable pair of Hahn is equivalent to being a
countable pair of Hahn of the first stable Baire class, a pair of Hahn of the first stable Baire
class, and a $\sigma$-continuous pair of Hahn. -/
theorem isStablePairOfHahn_tfae_normal [NormalSpace X] (g h : X → EReal) :
    List.TFAE [
      IsStablePairOfHahn g h,
      IsCountablePairOfHahn g h ∧ IsFirstStableBaireClass g ∧ IsFirstStableBaireClass h,
      IsPairOfHahn g h ∧ IsFirstStableBaireClass g ∧ IsFirstStableBaireClass h,
      IsPairOfHahn g h ∧ IsSigmaContinuous g ∧ IsSigmaContinuous h
    ] := by
  classical
  tfae_have 1 ↔ 2 := isStablePairOfHahn_tfae g h
  tfae_have 2 → 3 := fun ⟨hgh, hg, hh⟩ ↦ ⟨hgh.isPairOfHahn, hg, hh⟩
  tfae_have 3 → 4 := fun ⟨hgh, hg, hh⟩ ↦
    ⟨hgh, isFirstStableBaireClass_imp_isSigmaContinuous hg,
      isFirstStableBaireClass_imp_isSigmaContinuous hh⟩
  tfae_have 4 → 3 := fun ⟨hgh, hg, hh⟩ ↦
    ⟨hgh, isSigmaContinuous_imp_isFirstStableBaireClass hg,
      isSigmaContinuous_imp_isFirstStableBaireClass hh⟩
  tfae_have 3 → 2 := fun ⟨hgh, hg, hh⟩ ↦
    ⟨isCountablePairOfHahn_of_isPairOfHahn_and_firstStableBaire hgh hg hh, hg, hh⟩
  tfae_finish

end StablePairCharacterizations

end Papers.arxiv_2501_01261
