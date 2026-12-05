module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.OpenConeEuler
public import Papers.arxiv_2504_07752.ContinuousMotion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dehn–Sommerville Relations for Levels and Cyclic/Cocyclic Parameter Independence

Formalization of parameter independence for cyclic and cocyclic configurations
(`ex:cyclic-cocyclic`), the closed-face Euler-characteristic identity, and the Dehn–Sommerville
relations for levels in simple arrangements (`thm:DS-levels`, `eq:DS-f-poly`, `eq:DS-f-numbers`,
Appendix B) from Streltsova–Wagner (`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `sameMinorSign_cyclicConfig`, `dissectionPatterns_cyclicConfig_eq`,
  `dependencyPatterns_cyclicConfig_eq`, `fCount_cyclicConfig_eq`, `fPoly_cyclicConfig_eq`,
  `fStarPoly_cyclicConfig_eq`: parameter independence of cyclic configurations.
- `sameMinorSign_cocyclicConfig`, `dissectionPatterns_cocyclicConfig_eq`,
  `dependencyPatterns_cocyclicConfig_eq`, `fPoly_cocyclicConfig_eq`: parameter independence of
  cocyclic configurations.
- `sum_euler_dissection_le`: closed-face Euler characteristic
  $\sum_{F \in \mathcal{F}(V), F \le G} (-1)^{|F_0|} = (-1)^{r - 1}$ for $G \in \mathcal{F}(V)$.
- `sum_superfaces_in_dissection`: trivariate superface generating identity inside $\mathcal{F}(V)$.
- `pPoly_dehnSommerville`, `fPoly_dehnSommerville`, `fCount_dehnSommerville`,
  `fPoly_dehnSommerville_polytope`: homogeneous, bivariate, coefficient-wise, and polytopal
  Dehn–Sommerville relations for levels (`thm:DS-levels`, `eq:DS-f-poly`, `eq:DS-f-numbers`).

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 2 (`ex:cyclic-cocyclic`, L471–475): parameter independence of cyclic and cocyclic
  configurations.
- Section 1.1 (`thm:DS-levels`, `eq:DS-f-poly`, `eq:DS-f-numbers`, L249–265) and Appendix B
  (`app_proof-DS`, L855–881): `sum_euler_dissection_le`, `sum_superfaces_in_dissection`,
  `pPoly_dehnSommerville`, `fPoly_dehnSommerville`, `fCount_dehnSommerville`,
  `fPoly_dehnSommerville_polytope`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_07752

open scoped BigOperators Matrix

/-! ### 1. Parameter Independence of Cyclic and Cocyclic Configurations -/

section CyclicCocyclicInvariance

private lemma minorDet_cyclicConfig_pos {n r : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    (R : Finset (Fin n)) (hR : R.card = r) :
    0 < minorDet (cyclicConfig (r := r) t) R hR := by
  rw [minorDet_def]
  have hv : (Matrix.of fun a b ↦ cyclicConfig (r := r) t (R.orderEmbOfFin hR a) b) =
      Matrix.vandermonde (t ∘ R.orderEmbOfFin hR) := by
    ext a b; simp [cyclicConfig_apply, Matrix.vandermonde_apply]
  rw [hv, Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_Ioi.mp hj)
  exact sub_pos.mpr (ht ((R.orderEmbOfFin hR).strictMono hij))

/-- All cyclic configurations `cyclicConfig t` with strictly increasing parameter vectors
`t₁, t₂ : Fin n → ℝ` have identical minor signs (same oriented matroid / chirotope). -/
theorem sameMinorSign_cyclicConfig {n r : ℕ} {t₁ t₂ : Fin n → ℝ}
    (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    SameMinorSign (cyclicConfig (r := r) t₁) (cyclicConfig (r := r) t₂) := by
  refine (sameMinorSign_def _ _).mpr ⟨inGeneralPosition_cyclicConfig r ht₁.injective,
    inGeneralPosition_cyclicConfig r ht₂.injective, fun R hR ↦ ?_⟩
  rw [sign_pos (minorDet_cyclicConfig_pos ht₁ R hR),
    sign_pos (minorDet_cyclicConfig_pos ht₂ R hR)]

/-- Dissection patterns of `cyclicConfig t` are independent of strictly increasing `t`. -/
theorem dissectionPatterns_cyclicConfig_eq {n r : ℕ} (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    dissectionPatterns (cyclicConfig (r := r) t₁) =
      dissectionPatterns (cyclicConfig (r := r) t₂) :=
  dissectionPatterns_eq_of_same_minorSign hrn (sameMinorSign_cyclicConfig ht₁ ht₂)

/-- Dependency patterns of `cyclicConfig t` are independent of strictly increasing `t`. -/
theorem dependencyPatterns_cyclicConfig_eq {n r : ℕ} (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    dependencyPatterns (cyclicConfig (r := r) t₁) =
      dependencyPatterns (cyclicConfig (r := r) t₂) :=
  dependencyPatterns_eq_of_same_minorSign hrn (sameMinorSign_cyclicConfig ht₁ ht₂)

/-- Face counts `fCount` of `cyclicConfig t` are independent of strictly increasing `t`. -/
theorem fCount_cyclicConfig_eq {n r : ℕ} (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) (s t : ℕ) :
    fCount (cyclicConfig (r := r) t₁) s t = fCount (cyclicConfig (r := r) t₂) s t :=
  fCount_eq_of_same_minorSign hrn (sameMinorSign_cyclicConfig ht₁ ht₂) s t

/-- The `f`-polynomial of `cyclicConfig t` is independent of strictly increasing `t`. -/
theorem fPoly_cyclicConfig_eq {n r : ℕ} (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    fPoly (cyclicConfig (r := r) t₁) = fPoly (cyclicConfig (r := r) t₂) :=
  fPoly_eq_of_same_minorSign hrn (sameMinorSign_cyclicConfig ht₁ ht₂)

/-- The `f^*`-polynomial of `cyclicConfig t` is independent of strictly increasing `t`. -/
theorem fStarPoly_cyclicConfig_eq {n r : ℕ} (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    fStarPoly (cyclicConfig (r := r) t₁) = fStarPoly (cyclicConfig (r := r) t₂) := by
  classical
  have hpat := dependencyPatterns_cyclicConfig_eq hrn ht₁ ht₂
  have hfin : dependencyFinset (cyclicConfig (r := r) t₁) =
      dependencyFinset (cyclicConfig (r := r) t₂) := by
    ext F; simp [hpat]
  rw [fStarPoly_def, fStarPoly_def, hfin]

private lemma minorDet_cocyclicConfig_eq {n r : ℕ} (t : Fin n → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) :
    minorDet (cocyclicConfig (r := r) t) R hR =
      (∏ a : Fin r, (-1 : ℝ) ^ (R.orderEmbOfFin hR a).1) *
        minorDet (cyclicConfig (r := r) t) R hR := by
  let d : Fin r → ℝ := fun a ↦ (-1 : ℝ) ^ (R.orderEmbOfFin hR a).1
  have hmat : (Matrix.of fun a b ↦ cocyclicConfig (r := r) t (R.orderEmbOfFin hR a) b) =
      Matrix.diagonal d *
        (Matrix.of fun a b ↦ cyclicConfig (r := r) t (R.orderEmbOfFin hR a) b) := by
    ext a b
    simp [Matrix.diagonal_mul, cocyclicConfig_apply, cyclicConfig_apply, d]
  rw [minorDet_def, minorDet_def, hmat, Matrix.det_mul, Matrix.det_diagonal]

/-- All cocyclic configurations `cocyclicConfig t` with strictly increasing parameter vectors
`t₁, t₂ : Fin n → ℝ` have identical minor signs. -/
theorem sameMinorSign_cocyclicConfig {n r : ℕ} {t₁ t₂ : Fin n → ℝ}
    (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    SameMinorSign (cocyclicConfig (r := r) t₁) (cocyclicConfig (r := r) t₂) := by
  have hcyc := ((sameMinorSign_def _ _).mp (sameMinorSign_cyclicConfig (r := r) ht₁ ht₂)).2.2
  refine (sameMinorSign_def _ _).mpr ⟨inGeneralPosition_cocyclicConfig r ht₁.injective,
    inGeneralPosition_cocyclicConfig r ht₂.injective, fun R hR ↦ ?_⟩
  rw [minorDet_cocyclicConfig_eq t₁ R hR, minorDet_cocyclicConfig_eq t₂ R hR,
    sign_mul, sign_mul, hcyc R hR]

/-- Dissection patterns of `cocyclicConfig t` are independent of strictly increasing `t`. -/
theorem dissectionPatterns_cocyclicConfig_eq {n r : ℕ} (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    dissectionPatterns (cocyclicConfig (r := r) t₁) =
      dissectionPatterns (cocyclicConfig (r := r) t₂) :=
  dissectionPatterns_eq_of_same_minorSign hrn (sameMinorSign_cocyclicConfig ht₁ ht₂)

/-- Dependency patterns of `cocyclicConfig t` are independent of strictly increasing `t`. -/
theorem dependencyPatterns_cocyclicConfig_eq {n r : ℕ} (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    dependencyPatterns (cocyclicConfig (r := r) t₁) =
      dependencyPatterns (cocyclicConfig (r := r) t₂) :=
  dependencyPatterns_eq_of_same_minorSign hrn (sameMinorSign_cocyclicConfig ht₁ ht₂)

/-- The `f`-polynomial of `cocyclicConfig t` is independent of strictly increasing `t`. -/
theorem fPoly_cocyclicConfig_eq {n r : ℕ} (hrn : r ≤ n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    fPoly (cocyclicConfig (r := r) t₁) = fPoly (cocyclicConfig (r := r) t₂) :=
  fPoly_eq_of_same_minorSign hrn (sameMinorSign_cocyclicConfig ht₁ ht₂)

end CyclicCocyclicInvariance

/-! ### 2. Closed-Face Euler Characteristic (`sum_euler_dissection_le`) -/

section ClosedFaceEuler

private lemma fStarCount_diag_eq_zero_of_isPointed {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hVp : IsPointed V) (s : ℕ) : fStarCount V s s = 0 := by
  classical
  rw [fStarCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF ⟨hsum_cnt, hneg_cnt⟩
  obtain ⟨c, hc0, hc_sum, hFc⟩ :=
    (mem_dependencyPatterns_iff V F).mp ((mem_dependencyFinset_iff V F).mp hF)
  obtain ⟨u, hu⟩ := (isPointed_def V).mp hVp
  have hpos0 : posCount F = 0 := by omega
  have hle0 : ∀ i : Fin n, c i ≤ 0 := fun i ↦ by
    by_contra hgt
    push Not at hgt
    have hFi1 : F i = 1 := (hFc i).trans (sign_pos hgt)
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ F j = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hFi1⟩
    have hpos_ge : 1 ≤ posCount F := by
      rw [posCount_def]
      exact Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
  have hci₀_lt : c i₀ < 0 := lt_of_le_of_ne (hle0 i₀) hi₀
  have hdot0 : ∑ i : Fin n, c i * (u ⬝ᵥ V i) = 0 := by
    have hdot := congrArg (u ⬝ᵥ ·) hc_sum
    simpa [dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_comm] using hdot
  have hneg_sum : 0 < ∑ i : Fin n, -(c i * (u ⬝ᵥ V i)) := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hle0 i) (le_of_lt (hu i)))
    · exact neg_pos.mpr (mul_neg_of_neg_of_pos hci₀_lt (hu i₀))
  simp only [Finset.sum_neg_distrib] at hneg_sum
  linarith

private lemma sum_euler_dissection_le_aux : ∀ (r n : ℕ), 1 ≤ r → r ≤ n →
    ∀ (V : Fin n → Fin r → ℝ), TauCeti.InGeneralPosition V →
    ∀ (G : Fin n → SignType), G ∈ dissectionPatterns V →
    ∑ F ∈ (dissectionFinset V).filter (fun F ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
        (-1 : ℤ) ^ zeroCount F =
      (-1 : ℤ) ^ (r - 1)
  | 0, _, hr, _, _, _, _, _ => by omega
  | r' + 1, n, hr, hrn, V, hV, G, hG => by
    classical
    by_cases hzero : ∃ i : Fin n, G i = 0
    · obtain ⟨i, hi0⟩ := hzero
      have hzc_lt : zeroCount G < r' + 1 := zeroCount_lt_of_mem_dissectionPatterns hV hG
      have hzc_pos : 1 ≤ zeroCount G := by
        rw [zeroCount_def]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩⟩
      have hr'_pos : 1 ≤ r' := by omega
      rcases n with _ | n'
      · exact i.elim0
      have hr'_le : r' ≤ n' := by omega
      let V' : Fin n' → Fin r' → ℝ := contractConfig V i
      have hV' : TauCeti.InGeneralPosition V' := inGeneralPosition_contractConfig hV i
      let G' : Fin n' → SignType := G ∘ i.succAbove
      have hGins : Fin.insertNth (α := fun _ ↦ SignType) i 0 G' = G := by
        rw [← hi0]; exact insertNth_self_comp_succAbove i G
      have hG' : G' ∈ dissectionPatterns V' :=
        (dissectionPatterns_contractConfig hr'_le hV i G').mpr (hGins.symm ▸ hG)
      have hbij :
          ∑ F ∈ (dissectionFinset V).filter
              (fun F ↦ ∀ i : Fin (n' + 1), F i ≠ 0 → G i = F i),
              (-1 : ℤ) ^ zeroCount F =
            ∑ F' ∈ (dissectionFinset V').filter (fun F' ↦ ∀ k : Fin n', F' k ≠ 0 → G' k = F' k),
              (-1 : ℤ) * (-1 : ℤ) ^ zeroCount F' := by
        symm
        refine Finset.sum_bij (fun F' _ ↦ Fin.insertNth (α := fun _ ↦ SignType) i 0 F')
          (fun F' hF' ↦ ?_) (fun F₁ _ F₂ _ h ↦ ?_) (fun F hF ↦ ?_) (fun F' _ ↦ ?_)
        · obtain ⟨hF'M, hF'le⟩ := Finset.mem_filter.mp hF'
          have hFM : Fin.insertNth (α := fun _ ↦ SignType) i 0 F' ∈ dissectionPatterns V :=
            (dissectionPatterns_contractConfig hr'_le hV i F').mp
              ((mem_dissectionFinset_iff V' F').mp hF'M)
          refine Finset.mem_filter.mpr ⟨(mem_dissectionFinset_iff V _).mpr hFM, fun j hj ↦ ?_⟩
          rcases eq_or_ne j i with rfl | hne
          · simp at hj
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
            have hjk : F' k ≠ 0 := by simpa using hj
            simpa [G'] using hF'le k hjk
        · ext k; simpa using congrFun h (i.succAbove k)
        · obtain ⟨hFM, hFle⟩ := Finset.mem_filter.mp hF
          have hFi0 : F i = 0 := by
            by_contra hne
            have hGi : G i = F i := hFle i hne
            rw [hi0] at hGi; exact hne hGi.symm
          have hFins : Fin.insertNth (α := fun _ ↦ SignType) i 0 (F ∘ i.succAbove) = F := by
            rw [← hFi0]; exact insertNth_self_comp_succAbove i F
          have hF'M : (F ∘ i.succAbove) ∈ dissectionPatterns V' :=
            (dissectionPatterns_contractConfig hr'_le hV i _).mpr
              (hFins.symm ▸ (mem_dissectionFinset_iff V F).mp hFM)
          have hF'le : ∀ k : Fin n', (F ∘ i.succAbove) k ≠ 0 → G' k = (F ∘ i.succAbove) k :=
            fun k hk ↦ hFle (i.succAbove k) hk
          exact ⟨F ∘ i.succAbove,
            Finset.mem_filter.mpr ⟨(mem_dissectionFinset_iff V' _).mpr hF'M, hF'le⟩, hFins⟩
        · have hz : zeroCount (Fin.insertNth (α := fun _ ↦ SignType) i 0 F') = 1 + zeroCount F' :=
            by simpa using zeroCount_insertNth i 0 F'
          rw [hz, pow_add, pow_one]
      rw [hbij, ← Finset.mul_sum]
      have hrec := sum_euler_dissection_le_aux r' n' hr'_pos hr'_le V' hV' G' hG'
      convert congrArg ((-1 : ℤ) * ·) hrec using 1
      · have hexp : (r' - 1) + 1 = (r' + 1) - 1 := by omega
        rw [← pow_succ', hexp]
    · push Not at hzero
      let sg : Fin n → ℝ := fun i ↦ if G i = 1 then 1 else -1
      have hsg_ne : ∀ i : Fin n, sg i ≠ 0 := fun i ↦ by
        dsimp only [sg]; split_ifs <;> norm_num
      have hsg_sign : ∀ i : Fin n, SignType.sign (sg i) = G i := fun i ↦ by
        cases hGi : G i with
        | zero => exact (hzero i hGi).elim
        | pos => simp [sg, hGi, SignType.pos_eq_one]
        | neg => simp [sg, hGi, SignType.neg_eq_neg_one]
      let VG : Fin n → Fin (r' + 1) → ℝ := fun i ↦ sg i • V i
      have hVG_gp : TauCeti.InGeneralPosition VG := hV.smul sg hsg_ne
      obtain ⟨u₀, _, hGu₀⟩ := (mem_dissectionPatterns_iff V G).mp hG
      have hVG_pt : IsPointed VG := by
        refine (isPointed_def VG).mpr ⟨u₀, fun i ↦ ?_⟩
        have hdot : u₀ ⬝ᵥ VG i = sg i * (u₀ ⬝ᵥ V i) := by
          dsimp only [VG]; rw [dotProduct_smul, smul_eq_mul]
        rw [hdot]
        cases hGi : G i with
        | zero => exact (hzero i hGi).elim
        | pos =>
          have hsgi : sg i = 1 := by simp [sg, hGi, SignType.pos_eq_one]
          have hpos : 0 < u₀ ⬝ᵥ V i :=
            sign_eq_one_iff.mp ((hGu₀ i).symm.trans (by rw [hGi, SignType.pos_eq_one]))
          rw [hsgi, one_mul]; exact hpos
        | neg =>
          have hsgi : sg i = -1 := by simp [sg, hGi]
          have hneg : u₀ ⬝ᵥ V i < 0 :=
            sign_eq_neg_one_iff.mp ((hGu₀ i).symm.trans (by rw [hGi, SignType.neg_eq_neg_one]))
          rw [hsgi, neg_one_mul]; exact neg_pos.mpr hneg
      have hGsq : ∀ i : Fin n, G i * G i = 1 := fun i ↦ sign_sq_eq_one (hzero i)
      have hbij_mem : ∀ F' : Fin n → SignType,
          F' ∈ dissectionPatterns VG ↔ (fun i ↦ G i * F' i) ∈ dissectionPatterns V := by
        intro F'
        rw [mem_dissectionPatterns_iff, mem_dissectionPatterns_iff]
        constructor
        · rintro ⟨u, hu0, hFu⟩
          refine ⟨u, hu0, fun i ↦ ?_⟩
          have h1 : F' i = G i * SignType.sign (u ⬝ᵥ V i) := by
            rw [hFu i]
            dsimp only [VG]
            rw [dotProduct_smul, smul_eq_mul, sign_mul, hsg_sign i]
          rw [h1, ← mul_assoc, hGsq i, one_mul]
        · rintro ⟨u, hu0, hFu⟩
          refine ⟨u, hu0, fun i ↦ ?_⟩
          dsimp only [VG]
          rw [dotProduct_smul, smul_eq_mul, sign_mul, hsg_sign i]
          have h1 := congrArg (G i * ·) (hFu i)
          rwa [← mul_assoc, hGsq i, one_mul] at h1
      have hbij :
          ∑ F ∈ (dissectionFinset V).filter (fun F ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
              (-1 : ℤ) ^ zeroCount F =
            ∑ F' ∈ (dissectionFinset VG).filter (fun F' ↦ negCount F' = 0),
              (-1 : ℤ) ^ zeroCount F' := by
        symm
        refine Finset.sum_bij (fun F' _ i ↦ G i * F' i) (fun F' hF' ↦ ?_)
          (fun F₁ _ F₂ _ h ↦ ?_) (fun F hF ↦ ?_) (fun F' _ ↦ ?_)
        · obtain ⟨hF'M, hF'neg⟩ := Finset.mem_filter.mp hF'
          have hFM := (hbij_mem F').mp ((mem_dissectionFinset_iff VG F').mp hF'M)
          refine Finset.mem_filter.mpr ⟨(mem_dissectionFinset_iff V _).mpr hFM, fun i hne ↦ ?_⟩
          rw [negCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hF'neg
          have hFi_ne_neg1 : F' i ≠ -1 := hF'neg (Finset.mem_univ i)
          cases hGi : G i <;> cases hF'i : F' i <;> simp_all
        · ext i
          have hi := congrFun h i
          have h1 := congrArg (G i * ·) hi
          simpa only [← mul_assoc, hGsq i, one_mul] using h1
        · obtain ⟨hFM, hFle⟩ := Finset.mem_filter.mp hF
          let F' : Fin n → SignType := fun i ↦ G i * F i
          have hinv : (fun i ↦ G i * F' i) = F := funext fun i ↦ by
            dsimp only [F']; rw [← mul_assoc, hGsq i, one_mul]
          have hF'M : F' ∈ dissectionPatterns VG :=
            (hbij_mem F').mpr (hinv.symm ▸ (mem_dissectionFinset_iff V F).mp hFM)
          have hF'neg : negCount F' = 0 := by
            rw [negCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hneg
            dsimp only [F'] at hneg
            have hGi : G i ≠ 0 := hzero i
            by_cases hFi : F i = 0
            · rw [hFi, mul_zero] at hneg; revert hneg; decide
            · have hGF := hFle i hFi
              rw [← hGF, hGsq i] at hneg; revert hneg; decide
          exact ⟨F', Finset.mem_filter.mpr ⟨(mem_dissectionFinset_iff VG F').mpr hF'M, hF'neg⟩,
            hinv⟩
        · have hzc : zeroCount (fun i ↦ G i * F' i) = zeroCount F' := by
            rw [zeroCount_def, zeroCount_def]
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases hGi : G i with
            | zero => exact (hzero i hGi).elim
            | pos => simp
            | neg => cases F' i <;> decide
          rw [hzc]
      have heval_lhs :
          MvPolynomial.eval ![-1, (0 : ℤ)] (fPoly VG) =
            ∑ F' ∈ (dissectionFinset VG).filter (fun F' ↦ negCount F' = 0),
              (-1 : ℤ) ^ zeroCount F' := by
        rw [fPoly_def, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun F' _ ↦ ?_
        simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        by_cases hneg0 : negCount F' = 0 <;> simp [hneg0]
      have heval_rhs := congrArg (MvPolynomial.eval ![-1, (0 : ℤ)])
        (fPoly_eq_fStarPoly_sum hr hrn hVG_gp)
      simp only [map_sub, map_pow, map_add, map_mul, map_neg, map_one, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_sum] at heval_rhs
      have h0n : (-1 + 0 + 1 : ℤ) ^ n = 0 := by
        have hsum0 : (-1 + 0 + 1 : ℤ) = 0 := by ring
        rw [hsum0, zero_pow (by omega)]
      have hdbl : ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1),
          (fStarCount VG s t : ℤ) * (-(-1 : ℤ)) ^ (n - s) * (-1 + 0 : ℤ) ^ t *
            (-1 + 1 : ℤ) ^ (s - t) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
        rcases lt_trichotomy s t with hst | rfl | hts
        · have hf0 : fStarCount VG s t = 0 :=
            fStarCount_eq_zero_of_not_bounds hrn hVG_gp fun h ↦ not_le_of_gt hst h.2.2
          simp [hf0]
        · rw [fStarCount_diag_eq_zero_of_isPointed hVG_pt s]; simp
        · have hsub : s - t ≠ 0 := by omega
          have hz : (-1 + 1 : ℤ) ^ (s - t) = 0 := by
            have : (-1 + 1 : ℤ) = 0 := by ring
            rw [this, zero_pow hsub]
          rw [hz, mul_zero]
      rw [h0n, hdbl, sub_zero, zero_sub] at heval_rhs
      have hpow : -((-1 : ℤ) ^ (n - (r' + 1)) * (-1 : ℤ) ^ n) = (-1 : ℤ) ^ ((r' + 1) - 1) := by
        have hexp1 : (n - (r' + 1)) + n = 2 * (n - (r' + 1)) + (r' + 1) := by omega
        have hmul : (-1 : ℤ) ^ (n - (r' + 1)) * (-1 : ℤ) ^ n = (-1 : ℤ) ^ (r' + 1) := by
          rw [← pow_add, hexp1, pow_add, pow_mul]; norm_num
        rw [hmul, pow_succ, Nat.add_sub_cancel]; ring
      rw [hbij, ← heval_lhs, heval_rhs, hpow]
termination_by r _ => r

/-- Closed-face Euler-characteristic identity (`Appendix B`, L864–865):
for `1 ≤ r ≤ n`, `V` in general position, and `G ∈ ℱ(V)`,
`∑_{F ∈ ℱ(V), F ≤ G} (-1)^{|F_0|} = (-1)^{r - 1}`. -/
theorem sum_euler_dissection_le {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V)
    {G : Fin n → SignType} (hG : G ∈ dissectionPatterns V) :
    ∑ F ∈ (dissectionFinset V).filter (fun F ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
        (-1 : ℤ) ^ zeroCount F =
      (-1 : ℤ) ^ (r - 1) :=
  sum_euler_dissection_le_aux r n hr hrn V hV G hG

end ClosedFaceEuler

/-! ### 3. Dehn–Sommerville Relations for Levels (`thm:DS-levels`) -/

section DehnSommervilleRelations

private lemma sum_univ_superfaces_ge : ∀ {n : ℕ} (F : Fin n → SignType),
    ∑ G ∈ Finset.univ.filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount G *
        MvPolynomial.X 1 ^ negCount G * MvPolynomial.X 2 ^ zeroCount G =
      MvPolynomial.X 0 ^ posCount F * MvPolynomial.X 1 ^ negCount F *
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ zeroCount F
  | 0, F => by
    have hfilt : (Finset.univ.filter
        (fun G : Fin 0 → SignType ↦ ∀ i : Fin 0, F i ≠ 0 → G i = F i)) = {F} := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim G F, fun h i _ ↦ by rw [h]⟩
    have hp : posCount F = 0 := by rw [posCount_def]; simp
    have hn : negCount F = 0 := by rw [negCount_def]; simp
    have hz : zeroCount F = 0 := by rw [zeroCount_def]; simp
    rw [hfilt, Finset.sum_singleton, hp, hn, hz]
    simp
  | m + 1, F => by
    classical
    rw [Finset.sum_filter]
    let e := Fin.consEquiv (fun _ : Fin (m + 1) ↦ SignType)
    have heqv := Fintype.sum_equiv e
      (fun p ↦ if ∀ i : Fin (m + 1), F i ≠ 0 → e p i = F i then
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount (e p) *
          MvPolynomial.X 1 ^ negCount (e p) * MvPolynomial.X 2 ^ zeroCount (e p)
        else 0)
      (fun G ↦ if ∀ i : Fin (m + 1), F i ≠ 0 → G i = F i then
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount G *
          MvPolynomial.X 1 ^ negCount G * MvPolynomial.X 2 ^ zeroCount G
        else 0)
      (fun _ ↦ rfl)
    rw [← heqv, Fintype.sum_prod_type]
    let F' : Fin m → SignType := F ∘ (0 : Fin (m + 1)).succAbove
    have hFins : Fin.insertNth (α := fun _ ↦ SignType) 0 (F 0) F' = F :=
      insertNth_self_comp_succAbove 0 F
    have hsplit : ∀ (c : SignType) (G' : Fin m → SignType),
        (if ∀ i : Fin (m + 1), F i ≠ 0 → e (c, G') i = F i then
          (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount (e (c, G')) *
            MvPolynomial.X 1 ^ negCount (e (c, G')) * MvPolynomial.X 2 ^ zeroCount (e (c, G'))
          else 0) =
          (if (F 0 ≠ 0 → c = F 0) then
            (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ (if c = 1 then 1 else 0) *
              MvPolynomial.X 1 ^ (if c = -1 then 1 else 0) *
              MvPolynomial.X 2 ^ (if c = 0 then 1 else 0)
            else 0) *
            (if ∀ i : Fin m, F' i ≠ 0 → G' i = F' i then
              (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount G' *
                MvPolynomial.X 1 ^ negCount G' * MvPolynomial.X 2 ^ zeroCount G'
              else 0) := by
      intro c G'
      have hsign : (∀ i : Fin (m + 1), F i ≠ 0 → e (c, G') i = F i) ↔
          (F 0 ≠ 0 → c = F 0) ∧ (∀ i : Fin m, F' i ≠ 0 → G' i = F' i) := by
        constructor
        · intro h
          refine ⟨fun h0 ↦ ?_, fun k hk ↦ ?_⟩
          · simpa [e] using h 0 h0
          · simpa [e, F'] using h k.succ hk
        · rintro ⟨hc, hG'⟩ j hj
          refine Fin.cases ?_ (fun k ↦ ?_) j hj
          · intro h0; simpa [e] using hc h0
          · intro hk; simpa [e, F'] using hG' k hk
      have hp : posCount (e (c, G')) = (if c = 1 then 1 else 0) + posCount G' := by
        simpa [e] using posCount_insertNth 0 c G'
      have hn : negCount (e (c, G')) = (if c = -1 then 1 else 0) + negCount G' := by
        simpa [e] using negCount_insertNth 0 c G'
      have hz : zeroCount (e (c, G')) = (if c = 0 then 1 else 0) + zeroCount G' := by
        simpa [e] using zeroCount_insertNth 0 c G'
      simp only [hsign, hp, hn, hz]
      by_cases h1 : (F 0 ≠ 0 → c = F 0) <;>
        by_cases h2 : (∀ i : Fin m, F' i ≠ 0 → G' i = F' i)
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, pow_add, pow_add, pow_add]
        ring
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2, mul_zero]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have hih := sum_univ_superfaces_ge F'
    rw [Finset.sum_filter] at hih
    rw [hih]
    have hpF : posCount F = (if F 0 = 1 then 1 else 0) + posCount F' := by
      simpa [hFins] using posCount_insertNth 0 (F 0) F'
    have hnF : negCount F = (if F 0 = -1 then 1 else 0) + negCount F' := by
      simpa [hFins] using negCount_insertNth 0 (F 0) F'
    have hzF : zeroCount F = (if F 0 = 0 then 1 else 0) + zeroCount F' := by
      simpa [hFins] using zeroCount_insertNth 0 (F 0) F'
    rw [hpF, hnF, hzF]
    have huniv : (Finset.univ : Finset SignType) = {0, 1, -1} := by decide
    rw [huniv]
    simp only [Finset.sum_insert (by decide : (0 : SignType) ∉ ({1, -1} : Finset SignType)),
      Finset.sum_insert (by decide : (1 : SignType) ∉ ({-1} : Finset SignType)),
      Finset.sum_singleton]
    have h01 : ((0 : SignType) = 1) ↔ False := by decide
    have h0m : ((0 : SignType) = -1) ↔ False := by decide
    have h10 : ((1 : SignType) = 0) ↔ False := by decide
    have h1m : ((1 : SignType) = -1) ↔ False := by decide
    have hm0 : ((-1 : SignType) = 0) ↔ False := by decide
    have hm1 : ((-1 : SignType) = 1) ↔ False := by decide
    have hF0_cases : F 0 = 0 ∨ F 0 = 1 ∨ F 0 = -1 := by cases F 0 <;> simp
    rcases hF0_cases with hF0 | hF0 | hF0
    · rw [hF0]
      simp [h01, h0m, h10, hm0, pow_add]; ring
    · rw [hF0]
      simp [h01, h10, h1m, pow_add]; ring
    · rw [hF0]
      simp [h0m, hm0, hm1, pow_add]; ring

/-- Trivariate superface generating identity inside `dissectionFinset V` (Appendix B, L868):
for `r ≤ n`, `V` in general position, and `F ∈ ℱ(V)`,
`∑_{G ∈ ℱ(V), G ≥ F} x^{|G_+|} y^{|G_-|} z^{|G_0|} = x^{|F_+|} y^{|F_-|} (x + y + z)^{|F_0|}`. -/
theorem sum_superfaces_in_dissection {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V)
    {F : Fin n → SignType} (hF : F ∈ dissectionPatterns V) :
    ∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount G *
        MvPolynomial.X 1 ^ negCount G * MvPolynomial.X 2 ^ zeroCount G =
      MvPolynomial.X 0 ^ posCount F * MvPolynomial.X 1 ^ negCount F *
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ zeroCount F := by
  classical
  have hfilt : (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i) =
      Finset.univ.filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i) := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_dissectionFinset_iff]
    exact ⟨fun h ↦ h.2,
      fun hFG ↦ ⟨mem_dissectionPatterns_of_signLe hrn hV hF ((signLe_def F G).mpr hFG), hFG⟩⟩
  rw [hfilt]
  exact sum_univ_superfaces_ge F

/-- Homogeneous trivariate Dehn–Sommerville identity (Appendix B, L875):
`p_V(x, y, z) = (-1)^{r - 1} p_V(x, y, -(x + y + z))`. -/
theorem pPoly_dehnSommerville {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    pPoly V =
      MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) *
        MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0, MvPolynomial.X 1,
            -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)]
          (pPoly V) := by
  classical
  let M : (Fin n → SignType) → MvPolynomial (Fin 3) ℤ := fun G ↦
    MvPolynomial.X 0 ^ posCount G * MvPolynomial.X 1 ^ negCount G * MvPolynomial.X 2 ^ zeroCount G
  have hstep :
      MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * pPoly V =
        MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0, MvPolynomial.X 1,
            -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)]
          (pPoly V) := by
    have hlhs : MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * pPoly V =
        ∑ G ∈ dissectionFinset V,
          (∑ F ∈ (dissectionFinset V).filter (fun F ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
            MvPolynomial.C ((-1 : ℤ) ^ zeroCount F)) * M G := by
      rw [pPoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G hG ↦ ?_
      rw [← map_sum, sum_euler_dissection_le hr hrn hV ((mem_dissectionFinset_iff V G).mp hG)]
    have hswap :
        (∑ G ∈ dissectionFinset V,
          (∑ F ∈ (dissectionFinset V).filter (fun F ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
            MvPolynomial.C ((-1 : ℤ) ^ zeroCount F)) * M G) =
          ∑ F ∈ dissectionFinset V, MvPolynomial.C ((-1 : ℤ) ^ zeroCount F) *
            ∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
              M G := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
    have hrhs :
        (∑ F ∈ dissectionFinset V, MvPolynomial.C ((-1 : ℤ) ^ zeroCount F) *
            ∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
              M G) =
          MvPolynomial.eval₂ MvPolynomial.C
            ![MvPolynomial.X 0, MvPolynomial.X 1,
              -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)]
            (pPoly V) := by
      rw [pPoly_def, ← MvPolynomial.coe_eval₂Hom, map_sum]
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      rw [sum_superfaces_in_dissection hrn hV ((mem_dissectionFinset_iff V F).mp hF)]
      simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hpow : (MvPolynomial.C (-1 : ℤ) : MvPolynomial (Fin 3) ℤ) ^ zeroCount F *
          (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ zeroCount F =
          (-(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) ^ zeroCount F := by
        rw [← mul_pow]
        congr 1; simp
      rw [mul_left_comm, mul_assoc, hpow, ← mul_assoc]
    exact hlhs.trans (hswap.trans hrhs)
  have hsq : MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) *
      (MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) : MvPolynomial (Fin 3) ℤ) = 1 := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul]
    norm_num
  calc pPoly V
      = 1 * pPoly V := (one_mul _).symm
    _ = MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) *
          (MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * pPoly V) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) *
          MvPolynomial.eval₂ MvPolynomial.C
            ![MvPolynomial.X 0, MvPolynomial.X 1,
              -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)]
            (pPoly V) := by rw [hstep]

/-- Dehn–Sommerville relation for levels in bivariate polynomial form (`thm:DS-levels`,
`eq:DS-f-poly`, L254): `f_V(x, y) = (-1)^{r - 1} f_V(-(x + y + 1), y)`. -/
theorem fPoly_dehnSommerville {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    fPoly V =
      MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) *
        MvPolynomial.eval₂ MvPolynomial.C
          ![-(MvPolynomial.X 0 + MvPolynomial.X 1 + 1), MvPolynomial.X 1]
          (fPoly V) := by
  let ψ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 1, MvPolynomial.X 0]
  let φ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      ![MvPolynomial.X 0, MvPolynomial.X 1,
        -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)]
  let η : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      ![-(MvPolynomial.X 0 + MvPolynomial.X 1 + 1), MvPolynomial.X 1]
  have hcomp : ψ.comp φ = η.comp ψ := by
    refine MvPolynomial.ringHom_ext (fun a ↦ by simp [ψ, φ, η]) fun i ↦ ?_
    fin_cases i
    · simp [ψ, φ, η]
    · simp [ψ, φ, η]
    · simp [ψ, φ, η]; ring
  have h := congrArg ψ (pPoly_dehnSommerville hr hrn hV)
  have hlhs : ψ (pPoly V) = fPoly V := pPoly_eval_one_eq_fPoly V
  have hrhs : ψ (MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * φ (pPoly V)) =
      MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * η (fPoly V) := by
    rw [map_mul, MvPolynomial.eval₂Hom_C, ← RingHom.comp_apply, hcomp, RingHom.comp_apply, hlhs]
  have hres := hlhs.symm.trans (h.trans hrhs)
  dsimp only [η] at hres
  rwa [MvPolynomial.coe_eval₂Hom] at hres

private lemma single_zero_add_single_one_eq_iff (a b s t : ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single (0 : Fin 2) s + Finsupp.single 1 t ↔ a = s ∧ b = t := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma coeff_X0_pow_mul_X1_pow (a b s t : ℕ) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ a * MvPolynomial.X 1 ^ b).coeff
        (Finsupp.single 0 s + Finsupp.single 1 t) =
      if a = s ∧ b = t then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  simp only [single_zero_add_single_one_eq_iff]

private lemma coeff_add_add_one_pow_mul_X1_pow (j l s t : ℕ) :
    ((MvPolynomial.X 0 + MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) ℤ) ^ j *
        MvPolynomial.X 1 ^ l).coeff (Finsupp.single 0 s + Finsupp.single 1 t) =
      if l ≤ t then (Nat.choose j s : ℤ) * (Nat.choose (j - s) (t - l) : ℤ) else 0 := by
  classical
  have hadd : (MvPolynomial.X 0 + MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) ℤ) ^ j =
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
        MvPolynomial.C ((Nat.choose j a * Nat.choose (j - a) b : ℕ) : ℤ) *
          MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
    rw [add_assoc, add_pow]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcast : ((j.choose a : ℕ) : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C (j.choose a : ℤ) := by
      simp
    have hcast2 : (((j - a).choose b : ℕ) : MvPolynomial (Fin 2) ℤ) =
        MvPolynomial.C ((j - a).choose b : ℤ) := by simp
    rw [one_pow, mul_one, hcast, hcast2]
    push_cast
    rw [map_mul]
    ring
  rw [hadd, Finset.sum_mul]
  simp_rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ a b : ℕ,
      (MvPolynomial.C ((Nat.choose j a * Nat.choose (j - a) b : ℕ) : ℤ) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ a * MvPolynomial.X 1 ^ b *
          MvPolynomial.X 1 ^ l).coeff (Finsupp.single 0 s + Finsupp.single 1 t) =
        if a = s ∧ b + l = t then
          ((Nat.choose j a * Nat.choose (j - a) b : ℕ) : ℤ) else 0 := fun a b ↦ by
    have hmul : MvPolynomial.C ((Nat.choose j a * Nat.choose (j - a) b : ℕ) : ℤ) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ a * MvPolynomial.X 1 ^ b *
        MvPolynomial.X 1 ^ l =
        MvPolynomial.C ((Nat.choose j a * Nat.choose (j - a) b : ℕ) : ℤ) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ a * MvPolynomial.X 1 ^ (b + l)) := by
      rw [pow_add]; ring
    rw [hmul, MvPolynomial.coeff_C_mul, coeff_X0_pow_mul_X1_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hsj : s ≤ j
  · have ha : (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
        if a = s ∧ b + l = t then ((Nat.choose j a * Nat.choose (j - a) b : ℕ) : ℤ) else 0) =
        ∑ b ∈ Finset.range (j - s + 1),
          if b + l = t then ((Nat.choose j s * Nat.choose (j - s) b : ℕ) : ℤ) else 0 := by
      have hs_mem : s ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hsj)
      rw [← Finset.add_sum_erase _ _ hs_mem]
      have hrest : (∑ a ∈ (Finset.range (j + 1)).erase s, ∑ b ∈ Finset.range (j - a + 1),
          if a = s ∧ b + l = t then ((Nat.choose j a * Nat.choose (j - a) b : ℕ) : ℤ) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : a ≠ s := (Finset.mem_erase.mp ha).1
        exact ite_eq_right fun h ↦ hne h.1
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp
    rw [ha]
    split_ifs with hlt
    · by_cases htl : t - l ≤ j - s
      · have htl_mem : t - l ∈ Finset.range (j - s + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le htl)
        rw [← Finset.add_sum_erase _ _ htl_mem]
        have heq : t - l + l = t := Nat.sub_add_cancel hlt
        have hrest : (∑ b ∈ (Finset.range (j - s + 1)).erase (t - l),
            if b + l = t then ((Nat.choose j s * Nat.choose (j - s) b : ℕ) : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hne : b ≠ t - l := (Finset.mem_erase.mp hb).1
          exact ite_eq_right fun h ↦ hne (by omega)
        rw [ite_eq_left heq, hrest, add_zero]
        push_cast; rfl
      · have hzero : (∑ b ∈ Finset.range (j - s + 1),
            if b + l = t then ((Nat.choose j s * Nat.choose (j - s) b : ℕ) : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hb_le : b ≤ j - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          exact ite_eq_right fun h ↦ htl (by omega)
        rw [hzero, Nat.choose_eq_zero_of_lt (not_le.mp htl)]
        simp
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      exact ite_eq_right fun h ↦ hlt (by omega)
  · have hzero : (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
        if a = s ∧ b + l = t then ((Nat.choose j a * Nat.choose (j - a) b : ℕ) : ℤ) else 0) =
          0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hne : ¬ (a = s ∧ b + l = t) := fun h ↦ hsj (h.1 ▸ ha_le)
      exact ite_eq_right hne
    rw [hzero, Nat.choose_eq_zero_of_lt (not_le.mp hsj)]
    simp

/-- Dehn–Sommerville relations for levels in face-number form (`thm:DS-levels`,
`eq:DS-f-numbers`, L259): for `1 ≤ r ≤ n`, `V` in general position, and any `s, t : ℕ`,
`f_{s,t}(V) = ∑_{j < r} ∑_{l ≤ t} (-1)^{r - 1 - j} C(j, s) C(j - s, t - l) f_{j,l}(V)`. -/
theorem fCount_dehnSommerville {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) (s t : ℕ) :
    (fCount V s t : ℤ) =
      ∑ j ∈ Finset.range r, ∑ l ∈ Finset.range (t + 1),
        (-1 : ℤ) ^ (r - 1 - j) * (Nat.choose j s : ℤ) *
          (Nat.choose (j - s) (t - l) : ℤ) * (fCount V j l : ℤ) := by
  classical
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 s + Finsupp.single 1 t
  have hpoly := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff m)
    (fPoly_dehnSommerville hr hrn hV)
  change _ = _ at hpoly
  have hlhs : (fPoly V).coeff m = (fCount V s t : ℤ) := by
    rw [fPoly_def, MvPolynomial.coeff_sum]
    dsimp only [m]
    simp_rw [coeff_X0_pow_mul_X1_pow]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, fCount_def]
  have hrhs_expand :
      (MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) *
        MvPolynomial.eval₂ MvPolynomial.C
          ![-((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 1 + 1),
            MvPolynomial.X 1] (fPoly V)).coeff m =
      ∑ j ∈ Finset.range r, ∑ l ∈ Finset.range (n + 1),
        if l ≤ t then
          (-1 : ℤ) ^ (r - 1 - j) * (Nat.choose j s : ℤ) *
            (Nat.choose (j - s) (t - l) : ℤ) * (fCount V j l : ℤ)
        else 0 := by
    rw [fPoly_eq_sum hV, ← MvPolynomial.coe_eval₂Hom, map_sum, Finset.mul_sum,
      MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < r := Finset.mem_range.mp hj
    rw [map_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hneg : (-((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 1 + 1)) ^ j =
        MvPolynomial.C ((-1 : ℤ) ^ j) * (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
    have hexp : (-1 : ℤ) ^ (r - 1) * (-1 : ℤ) ^ j = (-1 : ℤ) ^ (r - 1 - j) := by
      have hsum_exp : (r - 1) + j = 2 * j + (r - 1 - j) := by omega
      rw [← pow_add, hsum_exp, pow_add, pow_mul]; norm_num
    have hfac :
        (MvPolynomial.C (-1 : ℤ) : MvPolynomial (Fin 2) ℤ) ^ (r - 1) *
          (MvPolynomial.C (fCount V j l : ℤ) *
            (-((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 1 + 1)) ^ j *
            MvPolynomial.X 1 ^ l) =
        MvPolynomial.C ((-1 : ℤ) ^ (r - 1 - j) * (fCount V j l : ℤ)) *
          (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 1 + 1) ^ j *
            MvPolynomial.X 1 ^ l) := by
      rw [← map_pow, hneg]
      calc MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) *
            (MvPolynomial.C (fCount V j l : ℤ) *
              (MvPolynomial.C ((-1 : ℤ) ^ j) *
                ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 1 + 1) ^ j) *
              MvPolynomial.X 1 ^ l)
          = (MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * MvPolynomial.C ((-1 : ℤ) ^ j) *
              MvPolynomial.C (fCount V j l : ℤ)) *
              (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 1 + 1) ^ j *
                MvPolynomial.X 1 ^ l) := by ring
        _ = MvPolynomial.C ((-1 : ℤ) ^ (r - 1 - j) * (fCount V j l : ℤ)) *
              (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) + MvPolynomial.X 1 + 1) ^ j *
                MvPolynomial.X 1 ^ l) := by
            rw [← map_mul, hexp, ← map_mul]
    rw [hfac, MvPolynomial.coeff_C_mul]
    dsimp only [m]
    rw [coeff_add_add_one_pow_mul_X1_pow j l s t]
    split_ifs <;> ring
  rw [hlhs, hrhs_expand] at hpoly
  rw [hpoly]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  let g : ℕ → ℤ := fun l ↦
    (-1 : ℤ) ^ (r - 1 - j) * (Nat.choose j s : ℤ) *
      (Nat.choose (j - s) (t - l) : ℤ) * (fCount V j l : ℤ)
  have h1 : (∑ l ∈ Finset.range (n + 1), if l ≤ t then g l else 0) =
      ∑ l ∈ Finset.range (min (n + 1) (t + 1)), g l := by
    rw [← Finset.sum_filter]
    congr 1; ext l
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    omega
  have h2 : (∑ l ∈ Finset.range (t + 1), g l) =
      ∑ l ∈ Finset.range (min (n + 1) (t + 1)), g l := by
    symm
    refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun l hl hnot ↦ ?_
    have hnl : n < l := by
      simp only [Finset.mem_range, lt_min_iff] at hl hnot
      omega
    have hf0 : fCount V j l = 0 :=
      fCount_eq_zero_of_not_bounds hV fun h ↦ by omega
    simp [g, hf0]
  exact h1.trans h2.symm

/-- Classical Dehn–Sommerville relation (`y = 0` specialization, `Remark` L263):
`f_V(x, 0) = (-1)^{r - 1} f_V(-(x + 1), 0)`. -/
theorem fPoly_dehnSommerville_polytope {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, 0] (fPoly V) =
      MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) *
        MvPolynomial.eval₂ MvPolynomial.C ![-(MvPolynomial.X 0 + 1), 0] (fPoly V) := by
  let φ : MvPolynomial (Fin 2) ℤ →+* MvPolynomial ℕ ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, 0]
  let η : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      ![-(MvPolynomial.X 0 + MvPolynomial.X 1 + 1), MvPolynomial.X 1]
  let χ : MvPolynomial (Fin 2) ℤ →+* MvPolynomial ℕ ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![-(MvPolynomial.X 0 + 1), 0]
  have hcomp : φ.comp η = χ := by
    refine MvPolynomial.ringHom_ext (fun a ↦ by simp [φ, η, χ]) fun i ↦ ?_
    fin_cases i
    · simp [φ, η, χ]
    · simp [φ, η, χ]
  have h := congrArg φ (fPoly_dehnSommerville hr hrn hV)
  have hrhs : φ (MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * η (fPoly V)) =
      MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * χ (fPoly V) := by
    rw [map_mul, MvPolynomial.eval₂Hom_C, ← RingHom.comp_apply, hcomp]
  have hres := h.trans hrhs
  dsimp only [φ, χ] at hres
  rwa [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom] at hres

end DehnSommervilleRelations

end Papers.arxiv_2504_07752
