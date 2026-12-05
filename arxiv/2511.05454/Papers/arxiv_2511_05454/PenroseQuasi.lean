module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Papers.arxiv_2511_05454.PenroseQuasiData

import PaperLib.LinearAlgebra.Projectivization.CrossRatio
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.IndexNormal

/-!
# The Penrose Spread Groupoid and Quasi-Penrose Points: Lemmas 3–4, Corollary 2, Theorem `PS4`

Section 4.2 of Kettinger (arXiv:2511.05454) under standard Lean axioms:

* Quasi-Penrose parameter sets $X'$, $Y'$ (`penroseQuasiXSet`, `penroseQuasiYSet`), extended
  8-point parameter sets $\widetilde{X} = X \cup X'$, $\widetilde{Y} = Y \cup Y'$
  (`penroseWildeXSet`, `penroseWildeYSet`), and the 40-point quasi-Penrose configuration
  $\mathcal{Q}$ (`quasiPenrose40Set`) disjoint from $\mathcal{P}$.
* Lemma 3 (`penroseAutWildeX_eq_range`, `penroseAutWildeX_iso_S4`): the 24 explicit matrices in
  `penroseGWXMatE` generate $\mathrm{Aut}_{\widetilde{X}}(\mathbb{P}^1_{\mathbb{C}}) \cong S_4$,
  strictly containing $\mathrm{Aut}_X(\mathbb{P}^1_{\mathbb{C}})$
  (`penroseWildeX_witness_not_mem_autX`).
* Lemma 4 (`penroseAutWildeY_eq_range`, `penroseAutWildeY_iso_S4`): the 24 explicit matrices in
  `penroseGWYMatE` generate $\mathrm{Aut}_{\widetilde{Y}}(\mathbb{P}^1_{\mathbb{C}}) \cong S_4$.
* Corollary 2 (`penroseLineStab_union_iso_S4`): for every line $L_i \in \mathcal{L}$,
  $\mathrm{Aut}_{L_i \cap (\mathcal{P} \cup \mathcal{Q})}(L_i) \cong S_4$.
* Theorem `PS4` (`ps4_distinct`, `ps4_prop`): simple projections of the full 10-line spread
  $\mathcal{L}$ preserve $\mathcal{P} \cup \mathcal{Q}$, the groupoids $(\mathcal{L}, \Pi^*)$ and
  $(\mathcal{L}, \Pi)$ are connected, and adjoining the explicit loop
  $\pi(L_2, L_4, L_0) \circ \pi(L_0, L_1, L_2)$ yields vertex group $S_4$.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### 1. Quasi-Penrose and Extended Parameter Sets $X', Y', \widetilde{X}, \widetilde{Y}$ -/

section QuasiWildeSets

/-- The $k$-th point of the quasi-Penrose parameter set $X' \subseteq \mathbb{P}^1_{\mathbb{C}}$.
-/
noncomputable def penroseQuasiXPt (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 4) : OnePoint ℂ :=
  ptOfVec (eisensteinToComplex t ht) (penroseQuasiXE k).1 (penroseQuasiXE k).2

/-- Evaluation of `penroseQuasiXPt` at `k : Fin 4`. -/
@[simp]
theorem penroseQuasiXPt_apply (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 4) :
    penroseQuasiXPt t ht k =
      ptOfVec (eisensteinToComplex t ht) (penroseQuasiXE k).1 (penroseQuasiXE k).2 := by rfl

/-- The 4-element quasi-Penrose parameter set $X' \subseteq \mathbb{P}^1_{\mathbb{C}}$. -/
noncomputable def penroseQuasiXSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (OnePoint ℂ) :=
  Set.range (penroseQuasiXPt t ht)

/-- Membership in `penroseQuasiXSet t ht`. -/
@[simp]
theorem mem_penroseQuasiXSet_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (z : OnePoint ℂ) :
    z ∈ penroseQuasiXSet t ht ↔ ∃ k : Fin 4, penroseQuasiXPt t ht k = z := Iff.rfl

/-- The $k$-th point of the quasi-Penrose parameter set $Y' \subseteq \mathbb{P}^1_{\mathbb{C}}$.
-/
noncomputable def penroseQuasiYPt (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 4) : OnePoint ℂ :=
  ptOfVec (eisensteinToComplex t ht) (penroseQuasiYE k).1 (penroseQuasiYE k).2

/-- Evaluation of `penroseQuasiYPt` at `k : Fin 4`. -/
@[simp]
theorem penroseQuasiYPt_apply (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 4) :
    penroseQuasiYPt t ht k =
      ptOfVec (eisensteinToComplex t ht) (penroseQuasiYE k).1 (penroseQuasiYE k).2 := by rfl

/-- The 4-element quasi-Penrose parameter set $Y' \subseteq \mathbb{P}^1_{\mathbb{C}}$. -/
noncomputable def penroseQuasiYSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (OnePoint ℂ) :=
  Set.range (penroseQuasiYPt t ht)

/-- Membership in `penroseQuasiYSet t ht`. -/
@[simp]
theorem mem_penroseQuasiYSet_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (z : OnePoint ℂ) :
    z ∈ penroseQuasiYSet t ht ↔ ∃ k : Fin 4, penroseQuasiYPt t ht k = z := Iff.rfl

/-- The $k$-th point of the extended parameter set $\widetilde{X} = X \cup X'$. -/
noncomputable def penroseWildeXPt (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 8) : OnePoint ℂ :=
  ptOfVec (eisensteinToComplex t ht) (penroseWildeXE k).1 (penroseWildeXE k).2

/-- Evaluation of `penroseWildeXPt` at `k : Fin 8`. -/
@[simp]
theorem penroseWildeXPt_apply (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 8) :
    penroseWildeXPt t ht k =
      ptOfVec (eisensteinToComplex t ht) (penroseWildeXE k).1 (penroseWildeXE k).2 := by rfl

/-- `penroseWildeXPt` agrees with `penroseXPt` on indices `0..3`. -/
theorem penroseWildeXPt_castAdd (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (j : Fin 4) :
    penroseWildeXPt t ht (Fin.castAdd 4 j) = penroseXPt t ht j := by
  simp [penroseWildeXPt_apply, penroseXPt_apply]

/-- `penroseWildeXPt` agrees with `penroseQuasiXPt` on indices `4..7`. -/
theorem penroseWildeXPt_natAdd (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (j : Fin 4) :
    penroseWildeXPt t ht (Fin.natAdd 4 j) = penroseQuasiXPt t ht j := by
  simp [penroseWildeXPt_apply, penroseQuasiXPt_apply]

/-- `penroseWildeXPt` agrees with `penroseQuasiXPt` on indices `j.addNat 4`. -/
theorem penroseWildeXPt_addNat (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (j : Fin 4) :
    penroseWildeXPt t ht (j.addNat 4) = penroseQuasiXPt t ht j := by
  simp [penroseWildeXPt_apply, penroseQuasiXPt_apply]

/-- The 8-element extended parameter set $\widetilde{X} = X \cup X'$. -/
noncomputable def penroseWildeXSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (OnePoint ℂ) :=
  Set.range (penroseWildeXPt t ht)

/-- Membership in `penroseWildeXSet t ht`. -/
@[simp]
theorem mem_penroseWildeXSet_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (z : OnePoint ℂ) :
    z ∈ penroseWildeXSet t ht ↔ ∃ k : Fin 8, penroseWildeXPt t ht k = z := Iff.rfl

/-- The $k$-th point of the extended parameter set $\widetilde{Y} = Y \cup Y'$. -/
noncomputable def penroseWildeYPt (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 8) : OnePoint ℂ :=
  ptOfVec (eisensteinToComplex t ht) (penroseWildeYE k).1 (penroseWildeYE k).2

/-- Evaluation of `penroseWildeYPt` at `k : Fin 8`. -/
@[simp]
theorem penroseWildeYPt_apply (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 8) :
    penroseWildeYPt t ht k =
      ptOfVec (eisensteinToComplex t ht) (penroseWildeYE k).1 (penroseWildeYE k).2 := by rfl

/-- `penroseWildeYPt` agrees with `penroseYPt` on indices `0..3`. -/
theorem penroseWildeYPt_castAdd (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (j : Fin 4) :
    penroseWildeYPt t ht (Fin.castAdd 4 j) = penroseYPt t ht j := by
  simp [penroseWildeYPt_apply, penroseYPt_apply]

/-- `penroseWildeYPt` agrees with `penroseQuasiYPt` on indices `4..7`. -/
theorem penroseWildeYPt_natAdd (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (j : Fin 4) :
    penroseWildeYPt t ht (Fin.natAdd 4 j) = penroseQuasiYPt t ht j := by
  simp [penroseWildeYPt_apply, penroseQuasiYPt_apply]

/-- `penroseWildeYPt` agrees with `penroseQuasiYPt` on indices `j.addNat 4`. -/
theorem penroseWildeYPt_addNat (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (j : Fin 4) :
    penroseWildeYPt t ht (j.addNat 4) = penroseQuasiYPt t ht j := by
  simp [penroseWildeYPt_apply, penroseQuasiYPt_apply]

/-- The 8-element extended parameter set $\widetilde{Y} = Y \cup Y'$. -/
noncomputable def penroseWildeYSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (OnePoint ℂ) :=
  Set.range (penroseWildeYPt t ht)

/-- Membership in `penroseWildeYSet t ht`. -/
@[simp]
theorem mem_penroseWildeYSet_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (z : OnePoint ℂ) :
    z ∈ penroseWildeYSet t ht ↔ ∃ k : Fin 8, penroseWildeYPt t ht k = z := Iff.rfl

/-- All 8 points of `penroseWildeXPt t ht` are pairwise distinct. -/
theorem penroseWildeXPt_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseWildeXPt t ht) := by
  intro j k hjk
  by_contra hne
  rw [penroseWildeXPt_apply, penroseWildeXPt_apply,
    ptOfVec_eq_iff (eisensteinToComplex t ht) (eisensteinToComplex_injective t ht)
      (penroseWildeXE_ne_zero j) (penroseWildeXE_ne_zero k)] at hjk
  exact penroseWildeXE_pair_ne hne hjk

/-- All 8 points of `penroseWildeYPt t ht` are pairwise distinct. -/
theorem penroseWildeYPt_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseWildeYPt t ht) := by
  intro j k hjk
  by_contra hne
  rw [penroseWildeYPt_apply, penroseWildeYPt_apply,
    ptOfVec_eq_iff (eisensteinToComplex t ht) (eisensteinToComplex_injective t ht)
      (penroseWildeYE_ne_zero j) (penroseWildeYE_ne_zero k)] at hjk
  exact penroseWildeYE_pair_ne hne hjk

/-- All 4 points of `penroseQuasiXPt t ht` are pairwise distinct. -/
theorem penroseQuasiXPt_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseQuasiXPt t ht) := by
  intro a b hab
  rw [← penroseWildeXPt_addNat t ht a, ← penroseWildeXPt_addNat t ht b] at hab
  have h := congrArg Fin.val (penroseWildeXPt_injective t ht hab)
  exact Fin.ext (by dsimp at h; omega)

/-- All 4 points of `penroseQuasiYPt t ht` are pairwise distinct. -/
theorem penroseQuasiYPt_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseQuasiYPt t ht) := by
  intro a b hab
  rw [← penroseWildeYPt_addNat t ht a, ← penroseWildeYPt_addNat t ht b] at hab
  have h := congrArg Fin.val (penroseWildeYPt_injective t ht hab)
  exact Fin.ext (by dsimp at h; omega)

/-- `penroseQuasiXSet t ht` is finite. -/
theorem penroseQuasiXSet_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseQuasiXSet t ht).Finite := Set.finite_range _

/-- `penroseQuasiYSet t ht` is finite. -/
theorem penroseQuasiYSet_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseQuasiYSet t ht).Finite := Set.finite_range _

/-- `penroseWildeXSet t ht` is finite. -/
theorem penroseWildeXSet_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseWildeXSet t ht).Finite := Set.finite_range _

/-- `penroseWildeYSet t ht` is finite. -/
theorem penroseWildeYSet_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseWildeYSet t ht).Finite := Set.finite_range _

/-- `penroseQuasiXSet t ht` has cardinality $4$. -/
theorem penroseQuasiX_card_four (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseQuasiXSet t ht).ncard = 4 := by
  rw [penroseQuasiXSet, Set.ncard_range_of_injective (penroseQuasiXPt_injective t ht)]; simp

/-- `penroseQuasiYSet t ht` has cardinality $4$. -/
theorem penroseQuasiY_card_four (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseQuasiYSet t ht).ncard = 4 := by
  rw [penroseQuasiYSet, Set.ncard_range_of_injective (penroseQuasiYPt_injective t ht)]; simp

/-- `penroseWildeXSet t ht` has cardinality $8$. -/
theorem penroseWildeX_card_eight (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseWildeXSet t ht).ncard = 8 := by
  rw [penroseWildeXSet, Set.ncard_range_of_injective (penroseWildeXPt_injective t ht)]; simp

/-- `penroseWildeYSet t ht` has cardinality $8$. -/
theorem penroseWildeY_card_eight (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseWildeYSet t ht).ncard = 8 := by
  rw [penroseWildeYSet, Set.ncard_range_of_injective (penroseWildeYPt_injective t ht)]; simp

/-- `penroseXSet t ht` and `penroseQuasiXSet t ht` are disjoint. -/
theorem penroseXSet_disjoint_penroseQuasiXSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Disjoint (penroseXSet t ht) (penroseQuasiXSet t ht) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [mem_penroseXSet_iff] at hz1
  rw [mem_penroseQuasiXSet_iff] at hz2
  obtain ⟨j, rfl⟩ := hz1
  obtain ⟨k, hk⟩ := hz2
  rw [← penroseWildeXPt_castAdd, ← penroseWildeXPt_addNat] at hk
  have h := congrArg Fin.val (penroseWildeXPt_injective t ht hk.symm)
  dsimp at h; omega

/-- `penroseYSet t ht` and `penroseQuasiYSet t ht` are disjoint. -/
theorem penroseYSet_disjoint_penroseQuasiYSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Disjoint (penroseYSet t ht) (penroseQuasiYSet t ht) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [mem_penroseYSet_iff] at hz1
  rw [mem_penroseQuasiYSet_iff] at hz2
  obtain ⟨j, rfl⟩ := hz1
  obtain ⟨k, hk⟩ := hz2
  rw [← penroseWildeYPt_castAdd, ← penroseWildeYPt_addNat] at hk
  have h := congrArg Fin.val (penroseWildeYPt_injective t ht hk.symm)
  dsimp at h; omega

/-- `penroseWildeXSet t ht` is the union of `penroseXSet t ht` and `penroseQuasiXSet t ht`. -/
theorem penroseWildeXSet_eq_union (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    penroseWildeXSet t ht = penroseXSet t ht ∪ penroseQuasiXSet t ht := by
  ext z
  simp only [Set.mem_union, mem_penroseWildeXSet_iff, mem_penroseXSet_iff,
    mem_penroseQuasiXSet_iff]
  constructor
  · rintro ⟨m, rfl⟩
    by_cases hm : m.1 < 4
    · refine Or.inl ⟨⟨m.1, hm⟩, ?_⟩
      rw [← penroseWildeXPt_castAdd]; congr 1
    · refine Or.inr ⟨⟨m.1 - 4, by omega⟩, ?_⟩
      rw [← penroseWildeXPt_addNat]; congr 1; exact Fin.ext (by dsimp; omega)
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd 4 j, penroseWildeXPt_castAdd t ht j⟩
    · exact ⟨j.addNat 4, penroseWildeXPt_addNat t ht j⟩

/-- `penroseWildeYSet t ht` is the union of `penroseYSet t ht` and `penroseQuasiYSet t ht`. -/
theorem penroseWildeYSet_eq_union (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    penroseWildeYSet t ht = penroseYSet t ht ∪ penroseQuasiYSet t ht := by
  ext z
  simp only [Set.mem_union, mem_penroseWildeYSet_iff, mem_penroseYSet_iff,
    mem_penroseQuasiYSet_iff]
  constructor
  · rintro ⟨m, rfl⟩
    by_cases hm : m.1 < 4
    · refine Or.inl ⟨⟨m.1, hm⟩, ?_⟩
      rw [← penroseWildeYPt_castAdd]; congr 1
    · refine Or.inr ⟨⟨m.1 - 4, by omega⟩, ?_⟩
      rw [← penroseWildeYPt_addNat]; congr 1; exact Fin.ext (by dsimp; omega)
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd 4 j, penroseWildeYPt_castAdd t ht j⟩
    · exact ⟨j.addNat 4, penroseWildeYPt_addNat t ht j⟩

end QuasiWildeSets

/-! ### 2. The 40 Quasi-Penrose Points $\mathcal{Q}$ and Incidences -/

section QuasiPenrosePoints

/-- The $(i, j)$-th point of the 40-point quasi-Penrose configuration $\mathcal{Q}$ in
$\mathbb{P}^3_{\mathbb{C}}$, lying on $L_i$. -/
noncomputable def quasiPenrose40Point (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (j : Fin 4) : ℙ ℂ (Fin 4 → ℂ) :=
  projLineEmbed (penroseLine t ht i)
    ((penroseParamLine t ht i).paramEquiv
      (if i.1 < 8 then penroseQuasiXPt t ht j else penroseQuasiYPt t ht j))

/-- Definitional unfolding of `quasiPenrose40Point`. -/
theorem quasiPenrose40Point_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) (j : Fin 4) :
    quasiPenrose40Point t ht i j =
      projLineEmbed (penroseLine t ht i)
        ((penroseParamLine t ht i).paramEquiv
          (if i.1 < 8 then penroseQuasiXPt t ht j else penroseQuasiYPt t ht j)) := by rfl

/-- All 40 quasi-Penrose points `quasiPenrose40Point t ht` are pairwise distinct. -/
theorem quasiPenrose40Point_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (fun p : Fin 10 × Fin 4 ↦ quasiPenrose40Point t ht p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hi : i₁ = i₂ := by
    by_contra hne
    have hinter := areSkew_iff_inter_eq_empty.mp (penroseLines_pairwise_skew t ht i₁ i₂ hne)
    have hm1 : quasiPenrose40Point t ht i₁ j₁ ∈
        ((penroseLine t ht i₁).coe : Set (ℙ ℂ (Fin 4 → ℂ))) :=
      projLineEmbed_mem _ _
    have hm2 : quasiPenrose40Point t ht i₂ j₂ ∈
        ((penroseLine t ht i₂).coe : Set (ℙ ℂ (Fin 4 → ℂ))) :=
      projLineEmbed_mem _ _
    dsimp only at h
    rw [← h] at hm2
    exact Set.notMem_empty _ (hinter ▸ Set.mem_inter hm1 hm2)
  subst hi
  have hpt := (penroseParamLine t ht i₁).paramEquiv.injective
    (projLineEmbed_injective _ h)
  have hj : j₁ = j₂ := by
    by_cases hi8 : i₁.1 < 8
    · simp only [hi8, ↓reduceIte] at hpt
      exact penroseQuasiXPt_injective t ht hpt
    · simp only [hi8, ↓reduceIte] at hpt
      exact penroseQuasiYPt_injective t ht hpt
  exact Prod.ext rfl hj

/-- Injectivity equivalence for `quasiPenrose40Point t ht`. -/
theorem quasiPenrose40Point_inj (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {i₁ i₂ : Fin 10} {j₁ j₂ : Fin 4} :
    quasiPenrose40Point t ht i₁ j₁ = quasiPenrose40Point t ht i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp
      (quasiPenrose40Point_injective t ht (a₁ := (i₁, j₁)) (a₂ := (i₂, j₂)) h),
    fun ⟨hi, hj⟩ ↦ hi ▸ hj ▸ rfl⟩

/-- The 40-point quasi-Penrose configuration $\mathcal{Q} \subseteq \mathbb{P}^3_{\mathbb{C}}$.
-/
noncomputable def quasiPenrose40Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  Set.range (fun p : Fin 10 × Fin 4 ↦ quasiPenrose40Point t ht p.1 p.2)

/-- Membership in `penroseQuasi` configuration `quasiPenrose40Set t ht`. -/
@[simp]
theorem mem_quasiPenrose40Set_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (P : ℙ ℂ (Fin 4 → ℂ)) :
    P ∈ quasiPenrose40Set t ht ↔ ∃ i : Fin 10, ∃ j : Fin 4, P = quasiPenrose40Point t ht i j :=
  ⟨by rintro ⟨⟨i, j⟩, rfl⟩; exact ⟨i, j, rfl⟩,
   by rintro ⟨i, j, rfl⟩; exact ⟨(i, j), rfl⟩⟩

/-- `quasiPenrose40Set t ht` is finite. -/
theorem quasiPenrose40Set_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (quasiPenrose40Set t ht).Finite := Set.finite_range _

/-- `quasiPenrose40Set t ht` has cardinality $40$. -/
theorem quasiPenrose40Set_ncard (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (quasiPenrose40Set t ht).ncard = 40 := by
  rw [quasiPenrose40Set, Set.ncard_range_of_injective (quasiPenrose40Point_injective t ht)]; simp

/-- `penrose40Set t ht` and `quasiPenrose40Set t ht` are disjoint. -/
theorem penrose40Set_disjoint_quasiPenrose40Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Disjoint (penrose40Set t ht) (quasiPenrose40Set t ht) := by
  rw [Set.disjoint_left]
  intro P hP40 hPQ
  rw [mem_quasiPenrose40Set_iff] at hPQ
  obtain ⟨i, j, rfl⟩ := hPQ
  have hmem : quasiPenrose40Point t ht i j ∈
      (penroseLine t ht i : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ penrose40Set t ht :=
    ⟨by rw [quasiPenrose40Point_def]; exact projLineEmbed_mem _ _, hP40⟩
  rw [penroseLine_inter_penrose40] at hmem
  obtain ⟨z, hz, hz_eq⟩ := hmem
  rw [quasiPenrose40Point_def] at hz_eq
  have heq := (penroseParamLine t ht i).paramEquiv.injective (projLineEmbed_injective _ hz_eq)
  by_cases hi8 : i.1 < 8
  · simp only [hi8, ↓reduceIte] at hz heq
    exact (penroseXSet_disjoint_penroseQuasiXSet t ht).notMem_of_mem_left hz
      (heq ▸ ⟨j, rfl⟩)
  · simp only [hi8, ↓reduceIte] at hz heq
    exact (penroseYSet_disjoint_penroseQuasiYSet t ht).notMem_of_mem_left hz
      (heq ▸ ⟨j, rfl⟩)

/-- Every point of `L_i ∩ quasiPenrose40Set t ht` corresponds to `penroseQuasiXSet t ht`
(`i < 8`) or `penroseQuasiYSet t ht` (`i = 8, 9`). -/
theorem penroseLine_inter_quasiPenrose40 (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (P : ℙ ℂ (Fin 4 → ℂ)) :
    P ∈ (penroseLine t ht i : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ quasiPenrose40Set t ht ↔
      ∃ z ∈ (if i.1 < 8 then penroseQuasiXSet t ht else penroseQuasiYSet t ht),
        P = projLineEmbed _ ((penroseParamLine t ht i).paramEquiv z) := by
  constructor
  · rintro ⟨hPL, hPQ⟩
    rw [mem_quasiPenrose40Set_iff] at hPQ
    obtain ⟨k, j, rfl⟩ := hPQ
    have hk : k = i := by
      by_contra hne
      have hinter := areSkew_iff_inter_eq_empty.mp (penroseLines_pairwise_skew t ht k i hne)
      have hm1 : quasiPenrose40Point t ht k j ∈
          ((penroseLine t ht k).coe : Set (ℙ ℂ (Fin 4 → ℂ))) :=
        projLineEmbed_mem _ _
      exact Set.notMem_empty _ (hinter ▸ Set.mem_inter hm1 hPL)
    subst hk
    refine ⟨if k.1 < 8 then penroseQuasiXPt t ht j else penroseQuasiYPt t ht j, ?_, rfl⟩
    by_cases hk8 : k.1 < 8 <;> simp only [hk8, ↓reduceIte] <;> exact ⟨j, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨by rw [penroseLine_def]; exact projLineEmbed_mem _ _, ?_⟩
    rw [mem_quasiPenrose40Set_iff]
    by_cases hi8 : i.1 < 8
    · simp only [hi8, ↓reduceIte, mem_penroseQuasiXSet_iff] at hz
      obtain ⟨j, rfl⟩ := hz
      exact ⟨i, j, by simp [quasiPenrose40Point_def, hi8]⟩
    · simp only [hi8, ↓reduceIte, mem_penroseQuasiYSet_iff] at hz
      obtain ⟨j, rfl⟩ := hz
      exact ⟨i, j, by simp [quasiPenrose40Point_def, hi8]⟩

/-- For `i < 8`, points of `L_i` in `quasiPenrose40Set t ht` are precisely
`paramEquiv '' penroseQuasiXSet`. -/
theorem penroseLine_inter_quasiPenrose40_lt (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (hi : i.1 < 8) (p : ℙ ℂ (penroseParamLine t ht i).line.coe.submodule) :
    projLineEmbed _ p ∈ quasiPenrose40Set t ht ↔
      ∃ z ∈ penroseQuasiXSet t ht, p = (penroseParamLine t ht i).paramEquiv z := by
  have h := penroseLine_inter_quasiPenrose40 t ht i (projLineEmbed _ p)
  simp only [hi, ↓reduceIte, Set.mem_inter_iff, penroseLine_def,
    projLineEmbed_mem _ p, true_and] at h
  rw [h]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (projLineEmbed_injective _).eq_iff

/-- For `i = 8, 9`, points of `L_i` in `quasiPenrose40Set t ht` are precisely
`paramEquiv '' penroseQuasiYSet`. -/
theorem penroseLine_inter_quasiPenrose40_ge (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (hi : 8 ≤ i.1) (p : ℙ ℂ (penroseParamLine t ht i).line.coe.submodule) :
    projLineEmbed _ p ∈ quasiPenrose40Set t ht ↔
      ∃ z ∈ penroseQuasiYSet t ht, p = (penroseParamLine t ht i).paramEquiv z := by
  have h := penroseLine_inter_quasiPenrose40 t ht i (projLineEmbed _ p)
  simp only [Nat.not_lt.mpr hi, ↓reduceIte, Set.mem_inter_iff, penroseLine_def,
    projLineEmbed_mem _ p, true_and] at h
  rw [h]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (projLineEmbed_injective _).eq_iff

/-- Characterization of `L_i ∩ (penrose40Set t ht ∪ quasiPenrose40Set t ht)` via
`penroseWildeXSet` (`i < 8`) and `penroseWildeYSet` (`i = 8, 9`). -/
theorem penroseLine_inter_doublePenrose (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (P : ℙ ℂ (Fin 4 → ℂ)) :
    P ∈ (penroseLine t ht i : Set (ℙ ℂ (Fin 4 → ℂ))) ∩
        (penrose40Set t ht ∪ quasiPenrose40Set t ht) ↔
      ∃ z ∈ (if i.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht),
        P = projLineEmbed _ ((penroseParamLine t ht i).paramEquiv z) := by
  rw [Set.inter_union_distrib_left, Set.mem_union, penroseLine_inter_penrose40,
    penroseLine_inter_quasiPenrose40]
  by_cases hi8 : i.1 < 8 <;>
    simp only [hi8, ↓reduceIte, penroseWildeXSet_eq_union, penroseWildeYSet_eq_union,
      Set.mem_union] <;>
    exact ⟨fun h ↦ h.elim (fun ⟨z, hz, hp⟩ ↦ ⟨z, Or.inl hz, hp⟩)
      (fun ⟨z, hz, hp⟩ ↦ ⟨z, Or.inr hz, hp⟩),
      fun ⟨z, hz, hp⟩ ↦ hz.elim (fun h1 ↦ Or.inl ⟨z, h1, hp⟩) (fun h2 ↦ Or.inr ⟨z, h2, hp⟩)⟩

/-- Parameter-coordinate characterization of `L_i ∩ (penrose40Set ∪ quasiPenrose40Set)`. -/
theorem penroseLine_inter_doublePenrose_param (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (z : OnePoint ℂ) :
    projLineEmbed (penroseLine t ht i) ((penroseParamLine t ht i).paramEquiv z) ∈
        penrose40Set t ht ∪ quasiPenrose40Set t ht ↔
      z ∈ (if i.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht) := by
  have h := penroseLine_inter_doublePenrose t ht i
    (projLineEmbed _ ((penroseParamLine t ht i).paramEquiv z))
  simp only [Set.mem_inter_iff, penroseLine_def, projLineEmbed_mem, true_and] at h
  rw [h]
  exact ⟨fun ⟨w, hw, heq⟩ ↦
      (penroseParamLine t ht i).paramEquiv.injective (projLineEmbed_injective _ heq) ▸ hw,
    fun hz ↦ ⟨z, hz, rfl⟩⟩

end QuasiPenrosePoints

/-! ### 3. Abstract 8-Point $S_4$ Stabilizer Classification -/

section EightPointS4

private lemma mat2_mul_vec_ne_zero (M : Matrix (Fin 2) (Fin 2) EisensteinInt) (hM : M.det ≠ 0)
    {u v : EisensteinInt} (huv : u ≠ 0 ∨ v ≠ 0) :
    M 0 0 * u + M 0 1 * v ≠ 0 ∨ M 1 0 * u + M 1 1 * v ≠ 0 := by
  by_contra h
  rw [not_or, not_ne_iff, not_ne_iff] at h
  have hu : M.det * u = 0 := by
    rw [Matrix.det_fin_two]; linear_combination M 1 1 * h.1 - M 0 1 * h.2
  have hv : M.det * v = 0 := by
    rw [Matrix.det_fin_two]; linear_combination -M 1 0 * h.1 + M 0 0 * h.2
  rcases huv with hu0 | hv0
  · exact hu0 ((mul_eq_zero.mp hu).resolve_left hM)
  · exact hv0 ((mul_eq_zero.mp hv).resolve_left hM)

private lemma pgl_action_on_ptOfVec {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    (M : Matrix (Fin 2) (Fin 2) EisensteinInt) (hM : M.det ≠ 0)
    {u v u' v' : EisensteinInt} (huv : u ≠ 0 ∨ v ≠ 0) (huv' : u' ≠ 0 ∨ v' ≠ 0)
    (hprop : (M 0 0 * u + M 0 1 * v) * v' = u' * (M 1 0 * u + M 1 1 * v)) :
    RingHom.mapPGL (eisensteinToComplex t ht) M (eisensteinToComplex_ne_zero t ht hM) •
        ptOfVec (eisensteinToComplex t ht) u v =
      ptOfVec (eisensteinToComplex t ht) u' v' := by
  have h_amb : eisensteinToComplex t ht u ≠ 0 ∨ eisensteinToComplex t ht v ≠ 0 :=
    huv.elim (fun h ↦ Or.inl (eisensteinToComplex_ne_zero t ht h))
      (fun h ↦ Or.inr (eisensteinToComplex_ne_zero t ht h))
  rw [RingHom.mapPGL_smul_ptOfVec _ M _ u v h_amb]
  exact (ptOfVec_eq_iff (eisensteinToComplex t ht) (eisensteinToComplex_injective t ht)
    (mat2_mul_vec_ne_zero M hM huv) huv').mpr hprop

private lemma pgl_eq_of_mat_prop (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {M N : Matrix (Fin 2) (Fin 2) EisensteinInt} (hM : M.det ≠ 0) (hN : N.det ≠ 0)
    (hprop : ∀ a b c d : Fin 2, M a b * N c d = M c d * N a b) :
    RingHom.mapPGL (eisensteinToComplex t ht) M (eisensteinToComplex_ne_zero t ht hM) =
      RingHom.mapPGL (eisensteinToComplex t ht) N (eisensteinToComplex_ne_zero t ht hN) := by
  rw [RingHom.mapPGL_def, RingHom.mapPGL_def, pglOfMat_eq_iff]
  have hM_ne : ∃ a b : Fin 2, M a b ≠ 0 := by
    by_contra h0; push Not at h0
    have hm0 : M = 0 := Matrix.ext h0
    rw [hm0] at hM; simp at hM
  obtain ⟨a, b, hab⟩ := hM_ne
  have hNab : N a b ≠ 0 := by
    intro h0; apply hN
    have hn0 : N = 0 := Matrix.ext fun c d ↦ by
      have hmul := hprop a b c d
      rw [h0, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hab
    rw [hn0]; simp
  let φ := eisensteinToComplex t ht
  have hca : φ (M a b) ≠ 0 := eisensteinToComplex_ne_zero t ht hab
  have hcb : φ (N a b) ≠ 0 := eisensteinToComplex_ne_zero t ht hNab
  refine ⟨φ (N a b) / φ (M a b), div_ne_zero hcb hca, Matrix.ext fun i j ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  rw [div_mul_eq_mul_div, div_eq_iff hca]
  have hij := congrArg φ (hprop i j a b)
  simp only [map_mul] at hij
  rw [mul_comm (φ (M i j)) (φ (N a b)), mul_comm (φ (M a b)) (φ (N i j))] at hij
  exact hij

private lemma eightPoint_stab_bundle (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (ptsE : Fin 8 → EisensteinInt × EisensteinInt)
    (hpts_ne : ∀ j, (ptsE j).1 ≠ 0 ∨ (ptsE j).2 ≠ 0)
    (hpts_inj : Function.Injective
      (fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2))
    (idx₀ idx₁ idx₂ : Fin 8) (h01 : idx₀ ≠ idx₁) (h02 : idx₀ ≠ idx₂) (h12 : idx₁ ≠ idx₂)
    (mats : Fin 24 → Matrix (Fin 2) (Fin 2) EisensteinInt)
    (hmats_det : ∀ k, (mats k).det ≠ 0)
    (hpres : ∀ (k : Fin 24) (j : Fin 8), ∃ m : Fin 8,
      (mats k 0 0 * (ptsE j).1 + mats k 0 1 * (ptsE j).2) * (ptsE m).2 =
        (ptsE m).1 * (mats k 1 0 * (ptsE j).1 + mats k 1 1 * (ptsE j).2))
    (block : Fin 8 → Fin 4) (hblock_cast : ∀ j : Fin 4, block (Fin.castAdd 4 j) = j)
    (hblock_compat : ∀ k : Fin 24, ∀ {j₁ j₂ m₁ m₂ : Fin 8},
      ((mats k 0 0 * (ptsE j₁).1 + mats k 0 1 * (ptsE j₁).2) * (ptsE m₁).2 =
        (ptsE m₁).1 * (mats k 1 0 * (ptsE j₁).1 + mats k 1 1 * (ptsE j₁).2)) →
      ((mats k 0 0 * (ptsE j₂).1 + mats k 0 1 * (ptsE j₂).2) * (ptsE m₂).2 =
        (ptsE m₂).1 * (mats k 1 0 * (ptsE j₂).1 + mats k 1 1 * (ptsE j₂).2)) →
      block j₁ = block j₂ → block m₁ = block m₂)
    (hblock_inj : ∀ {k₁ k₂ : Fin 24}, k₁ ≠ k₂ → ∃ j : Fin 4, ∀ m₁ m₂ : Fin 8,
      ((mats k₁ 0 0 * (ptsE (Fin.castAdd 4 j)).1 +
          mats k₁ 0 1 * (ptsE (Fin.castAdd 4 j)).2) * (ptsE m₁).2 =
        (ptsE m₁).1 * (mats k₁ 1 0 * (ptsE (Fin.castAdd 4 j)).1 +
          mats k₁ 1 1 * (ptsE (Fin.castAdd 4 j)).2)) →
      ((mats k₂ 0 0 * (ptsE (Fin.castAdd 4 j)).1 +
          mats k₂ 0 1 * (ptsE (Fin.castAdd 4 j)).2) * (ptsE m₂).2 =
        (ptsE m₂).1 * (mats k₂ 1 0 * (ptsE (Fin.castAdd 4 j)).1 +
          mats k₂ 1 1 * (ptsE (Fin.castAdd 4 j)).2)) →
      block m₁ ≠ block m₂)
    (htriple : ∀ {i₀ i₁ i₂ : Fin 8}, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      ∃ M : Matrix (Fin 2) (Fin 2) EisensteinInt,
        M.det ≠ 0 ∧
        ((M 0 0 * (ptsE idx₀).1 + M 0 1 * (ptsE idx₀).2) * (ptsE i₀).2 =
          (ptsE i₀).1 * (M 1 0 * (ptsE idx₀).1 + M 1 1 * (ptsE idx₀).2)) ∧
        ((M 0 0 * (ptsE idx₁).1 + M 0 1 * (ptsE idx₁).2) * (ptsE i₁).2 =
          (ptsE i₁).1 * (M 1 0 * (ptsE idx₁).1 + M 1 1 * (ptsE idx₁).2)) ∧
        ((M 0 0 * (ptsE idx₂).1 + M 0 1 * (ptsE idx₂).2) * (ptsE i₂).2 =
          (ptsE i₂).1 * (M 1 0 * (ptsE idx₂).1 + M 1 1 * (ptsE idx₂).2)) ∧
        ((∀ j : Fin 8, ∃ m : Fin 8,
          (M 0 0 * (ptsE j).1 + M 0 1 * (ptsE j).2) * (ptsE m).2 =
            (ptsE m).1 * (M 1 0 * (ptsE j).1 + M 1 1 * (ptsE j).2)) →
          ∃ k : Fin 24, ∀ a b c d : Fin 2, M a b * mats k c d = M c d * mats k a b)) :
    let pts := fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2
    let S := Set.range pts
    let pglOf := fun k ↦ RingHom.mapPGL (eisensteinToComplex t ht) (mats k)
      (eisensteinToComplex_ne_zero t ht (hmats_det k))
    (stabSetPGL S : Set PGL(2, ℂ)) = Set.range pglOf ∧
      Function.Injective pglOf ∧ Nonempty (stabSetPGL S ≃* Equiv.Perm (Fin 4)) := by
  dsimp only
  set pts := fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2
  set S := Set.range pts
  set pglOf := fun k ↦ RingHom.mapPGL (eisensteinToComplex t ht) (mats k)
    (eisensteinToComplex_ne_zero t ht (hmats_det k))
  have hpgl_mem (k : Fin 24) : pglOf k ∈ stabSetPGL S := by
    refine mem_stabSetPGL_of_finite (Set.finite_range pts) ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨m, hm⟩ := hpres k j
    exact ⟨m, (pgl_action_on_ptOfVec ht (mats k) (hmats_det k)
      (hpts_ne j) (hpts_ne m) hm).symm⟩
  have hrange : (stabSetPGL S : Set PGL(2, ℂ)) = Set.range pglOf := by
    ext γ
    refine ⟨fun hγ ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ hpgl_mem k⟩
    have hmem_idx (idx : Fin 8) : ∃ i : Fin 8, γ • pts idx = pts i := by
      have h := (mem_stabSetPGL_iff.mp hγ (pts idx)).mpr ⟨idx, rfl⟩
      rcases h with ⟨i, hi⟩; exact ⟨i, hi.symm⟩
    obtain ⟨i₀, hi₀⟩ := hmem_idx idx₀
    obtain ⟨i₁, hi₁⟩ := hmem_idx idx₁
    obtain ⟨i₂, hi₂⟩ := hmem_idx idx₂
    have hi01 : i₀ ≠ i₁ := fun heq ↦ h01 (hpts_inj (MulAction.injective γ
      (hi₀.trans (heq ▸ hi₁.symm))))
    have hi02 : i₀ ≠ i₂ := fun heq ↦ h02 (hpts_inj (MulAction.injective γ
      (hi₀.trans (heq ▸ hi₂.symm))))
    have hi12 : i₁ ≠ i₂ := fun heq ↦ h12 (hpts_inj (MulAction.injective γ
      (hi₁.trans (heq ▸ hi₂.symm))))
    obtain ⟨M, hM_det, hM0, hM1, hM2, hM_cls⟩ := htriple hi01 hi02 hi12
    set γM := RingHom.mapPGL (eisensteinToComplex t ht) M
      (eisensteinToComplex_ne_zero t ht hM_det)
    have huniq := OnePoint.existsUnique_pgl_smul_three
      (hpts_inj.ne h01) (hpts_inj.ne h02) (hpts_inj.ne h12)
      (hpts_inj.ne hi01) (hpts_inj.ne hi02) (hpts_inj.ne hi12)
    have hγ_eq : γ = γM := huniq.unique ⟨hi₀, hi₁, hi₂⟩
      ⟨pgl_action_on_ptOfVec ht M hM_det (hpts_ne idx₀) (hpts_ne i₀) hM0,
        pgl_action_on_ptOfVec ht M hM_det (hpts_ne idx₁) (hpts_ne i₁) hM1,
        pgl_action_on_ptOfVec ht M hM_det (hpts_ne idx₂) (hpts_ne i₂) hM2⟩
    have hpresM : ∀ j : Fin 8, ∃ m : Fin 8,
        (M 0 0 * (ptsE j).1 + M 0 1 * (ptsE j).2) * (ptsE m).2 =
          (ptsE m).1 * (M 1 0 * (ptsE j).1 + M 1 1 * (ptsE j).2) := by
      intro j
      obtain ⟨m, hm⟩ := (mem_stabSetPGL_iff.mp hγ (pts j)).mpr ⟨j, rfl⟩
      refine ⟨m, ?_⟩
      have hact : γM • pts j = pts m := hγ_eq ▸ hm.symm
      have h_amb : eisensteinToComplex t ht (ptsE j).1 ≠ 0 ∨
          eisensteinToComplex t ht (ptsE j).2 ≠ 0 :=
        (hpts_ne j).elim (fun h ↦ Or.inl (eisensteinToComplex_ne_zero t ht h))
          (fun h ↦ Or.inr (eisensteinToComplex_ne_zero t ht h))
      dsimp only [pts] at hact
      rw [RingHom.mapPGL_smul_ptOfVec _ M _ _ _ h_amb,
        ptOfVec_eq_iff (eisensteinToComplex t ht) (eisensteinToComplex_injective t ht)
          (mat2_mul_vec_ne_zero M hM_det (hpts_ne j)) (hpts_ne m)] at hact
      exact hact
    obtain ⟨k, hk⟩ := hM_cls hpresM
    exact ⟨k, (pgl_eq_of_mat_prop t ht hM_det (hmats_det k) hk).symm.trans hγ_eq.symm⟩
  have hpgl_act_rel {k : Fin 24} {j m : Fin 8} (h : pglOf k • pts j = pts m) :
      (mats k 0 0 * (ptsE j).1 + mats k 0 1 * (ptsE j).2) * (ptsE m).2 =
        (ptsE m).1 * (mats k 1 0 * (ptsE j).1 + mats k 1 1 * (ptsE j).2) := by
    obtain ⟨m', hm'⟩ := hpres k j
    have hm_eq : m = m' := hpts_inj (h.symm.trans
      (pgl_action_on_ptOfVec ht (mats k) (hmats_det k) (hpts_ne j) (hpts_ne m') hm'))
    exact hm_eq ▸ hm'
  have hpgl_inj : Function.Injective pglOf := by
    intro k₁ k₂ h12
    by_contra hne
    obtain ⟨j, hj⟩ := hblock_inj hne
    obtain ⟨m₁, hm₁⟩ := hpres k₁ (Fin.castAdd 4 j)
    obtain ⟨m₂, hm₂⟩ := hpres k₂ (Fin.castAdd 4 j)
    have hact1 := pgl_action_on_ptOfVec ht (mats k₁) (hmats_det k₁)
      (hpts_ne (Fin.castAdd 4 j)) (hpts_ne m₁) hm₁
    have hact2 := pgl_action_on_ptOfVec ht (mats k₂) (hmats_det k₂)
      (hpts_ne (Fin.castAdd 4 j)) (hpts_ne m₂) hm₂
    have hm_eq : m₁ = m₂ := hpts_inj (hact1.symm.trans ((congrArg (· • _) h12).trans hact2))
    exact hj m₁ m₂ hm₁ hm₂ (congrArg block hm_eq)
  have hact_stab (γ : stabSetPGL S) (j : Fin 8) :
      ∃ m : Fin 8, (γ : PGL(2, ℂ)) • pts j = pts m := by
    obtain ⟨m, hm⟩ := (mem_stabSetPGL_iff.mp γ.2 (pts j)).mpr ⟨j, rfl⟩
    exact ⟨m, hm.symm⟩
  let σfun (γ : stabSetPGL S) (a : Fin 4) : Fin 4 :=
    block (Classical.choose (hact_stab γ (Fin.castAdd 4 a)))
  have mem_range_pgl (γ : stabSetPGL S) : ∃ k : Fin 24, pglOf k = γ.1 := by
    rw [← Set.mem_range, ← hrange]; exact γ.2
  have hblock_act (γ : stabSetPGL S) {j m : Fin 8} (hjm : (γ : PGL(2, ℂ)) • pts j = pts m) :
      σfun γ (block j) = block m := by
    obtain ⟨k, hk⟩ := mem_range_pgl γ
    set j₂ := Fin.castAdd 4 (block j)
    set m₂ := Classical.choose (hact_stab γ j₂)
    have hm₂ : (γ : PGL(2, ℂ)) • pts j₂ = pts m₂ := Classical.choose_spec (hact_stab γ j₂)
    rw [← hk] at hjm hm₂
    exact hblock_compat k (hpgl_act_rel hm₂) (hpgl_act_rel hjm) (hblock_cast (block j))
  have hσ_one (a : Fin 4) : σfun 1 a = a := by
    have h1 : ((1 : stabSetPGL S) : PGL(2, ℂ)) • pts (Fin.castAdd 4 a) =
        pts (Fin.castAdd 4 a) := one_smul _ _
    have hb := hblock_act 1 h1
    rwa [hblock_cast a] at hb
  have hσ_mul (γ₁ γ₂ : stabSetPGL S) (a : Fin 4) :
      σfun (γ₁ * γ₂) a = σfun γ₁ (σfun γ₂ a) := by
    set j₀ := Fin.castAdd 4 a
    set m₂ := Classical.choose (hact_stab γ₂ j₀)
    have hm₂ : (γ₂ : PGL(2, ℂ)) • pts j₀ = pts m₂ := Classical.choose_spec (hact_stab γ₂ j₀)
    set m₁ := Classical.choose (hact_stab γ₁ m₂)
    have hm₁ : (γ₁ : PGL(2, ℂ)) • pts m₂ = pts m₁ := Classical.choose_spec (hact_stab γ₁ m₂)
    have hm₁₂ : ((γ₁ * γ₂ : stabSetPGL S) : PGL(2, ℂ)) • pts j₀ = pts m₁ := by
      change (γ₁.1 * γ₂.1) • pts j₀ = pts m₁; rw [mul_smul, hm₂, hm₁]
    have hleft := hblock_act (γ₁ * γ₂) hm₁₂
    have hright := hblock_act γ₁ hm₁
    rw [hblock_cast a] at hleft
    have hm₂b : block m₂ = σfun γ₂ a := (hblock_act γ₂ hm₂).symm.trans (by rw [hblock_cast a])
    rw [hleft, ← hright, hm₂b]
  let φ : stabSetPGL S →* Equiv.Perm (Fin 4) :=
    { toFun := fun γ ↦
        { toFun := σfun γ
          invFun := σfun γ⁻¹
          left_inv := fun a ↦ by rw [← hσ_mul, inv_mul_cancel, hσ_one]
          right_inv := fun a ↦ by rw [← hσ_mul, mul_inv_cancel, hσ_one] }
      map_one' := Equiv.ext hσ_one
      map_mul' := fun γ₁ γ₂ ↦ Equiv.ext (hσ_mul γ₁ γ₂) }
  have hφ_inj : Function.Injective φ := fun γ₁ γ₂ h12 ↦ by
    obtain ⟨k₁, hk₁⟩ := mem_range_pgl γ₁
    obtain ⟨k₂, hk₂⟩ := mem_range_pgl γ₂
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      obtain ⟨j, hj⟩ := hblock_inj hne
      obtain ⟨m₁, hm₁⟩ := hpres k₁ (Fin.castAdd 4 j)
      obtain ⟨m₂, hm₂⟩ := hpres k₂ (Fin.castAdd 4 j)
      have hact1 : (γ₁ : PGL(2, ℂ)) • pts (Fin.castAdd 4 j) = pts m₁ :=
        hk₁ ▸ pgl_action_on_ptOfVec ht (mats k₁) (hmats_det k₁)
          (hpts_ne (Fin.castAdd 4 j)) (hpts_ne m₁) hm₁
      have hact2 : (γ₂ : PGL(2, ℂ)) • pts (Fin.castAdd 4 j) = pts m₂ :=
        hk₂ ▸ pgl_action_on_ptOfVec ht (mats k₂) (hmats_det k₂)
          (hpts_ne (Fin.castAdd 4 j)) (hpts_ne m₂) hm₂
      have hb1 : σfun γ₁ j = block m₁ := by
        have h := hblock_act γ₁ hact1; rwa [hblock_cast j] at h
      have hb2 : σfun γ₂ j = block m₂ := by
        have h := hblock_act γ₂ hact2; rwa [hblock_cast j] at h
      have hfun : σfun γ₁ j = σfun γ₂ j := DFunLike.congr_fun h12 j
      exact hj m₁ m₂ hm₁ hm₂ (hb1.symm.trans (hfun.trans hb2))
    exact Subtype.ext (hk₁.symm.trans ((congrArg pglOf hk_eq).trans hk₂))
  let e24 : Fin 24 ≃ stabSetPGL S := Equiv.ofBijective
    (fun k ↦ ⟨pglOf k, hpgl_mem k⟩)
    ⟨fun _ _ h ↦ hpgl_inj (congrArg Subtype.val h),
      fun γ ↦ by obtain ⟨k, hk⟩ := mem_range_pgl γ; exact ⟨k, Subtype.ext hk⟩⟩
  have hcard : Nat.card (stabSetPGL S) = Nat.card (Equiv.Perm (Fin 4)) := by
    rw [← Nat.card_congr e24, Nat.card_fin, Nat.card_perm, Nat.card_fin]; decide
  have : Finite (stabSetPGL S) := Equiv.finite_iff e24 |>.mp inferInstance
  refine ⟨hrange, hpgl_inj, ⟨MulEquiv.ofBijective φ
    ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)⟩⟩

end EightPointS4

/-! ### 4. Lemma 3: $\mathrm{Aut}_{\widetilde{X}}(\mathbb{P}^1_{\mathbb{C}}) =
G_{\widetilde{X}} \cong S_4$ -/

section Lemma3AutWildeX

/-- The 24 elements of $G_{\widetilde{X}} \subseteq \mathrm{PGL}(2, \mathbb{C})$
(Section 4.2, Lemma 3). -/
noncomputable def penroseGWXPGL (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 24) : PGL(2, ℂ) :=
  RingHom.mapPGL (eisensteinToComplex t ht) (penroseGWXMatE k)
    (eisensteinToComplex_ne_zero t ht (penroseGWXMatE_det_ne_zero k))

/-- Unapplied definitional equality for `penroseGWXPGL`. -/
theorem penroseGWXPGL_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 24) :
    penroseGWXPGL t ht k = RingHom.mapPGL (eisensteinToComplex t ht) (penroseGWXMatE k)
      (eisensteinToComplex_ne_zero t ht (penroseGWXMatE_det_ne_zero k)) := by rfl

private lemma penroseWildeX_stab_bundle (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (stabSetPGL (penroseWildeXSet t ht) : Set PGL(2, ℂ)) = Set.range (penroseGWXPGL t ht) ∧
      Function.Injective (penroseGWXPGL t ht) ∧
      Nonempty (stabSetPGL (penroseWildeXSet t ht) ≃* Equiv.Perm (Fin 4)) := by
  have hinj : Function.Injective
      (fun j ↦ ptOfVec (eisensteinToComplex t ht)
        (penroseWildeXE j).1 (penroseWildeXE j).2) := by
    simpa only [← penroseWildeXPt_apply] using penroseWildeXPt_injective t ht
  have hS : Set.range (fun j ↦ ptOfVec (eisensteinToComplex t ht)
      (penroseWildeXE j).1 (penroseWildeXE j).2) = penroseWildeXSet t ht := by
    ext z; simp [penroseWildeXPt_apply]
  have h := eightPoint_stab_bundle t ht penroseWildeXE penroseWildeXE_ne_zero hinj
    0 1 4 (by decide) (by decide) (by decide)
    penroseGWXMatE penroseGWXMatE_det_ne_zero penroseGWXMatE_preserves
    penroseWildeXBlock penroseWildeXBlock_castAdd
    (fun k ↦ penroseGWXMatE_block_compat k)
    (fun hne ↦ penroseGWXMatE_block_inj hne)
    (fun h01 h02 h12 ↦ ⟨_, penroseWildeX_triple_classify h01 h02 h12⟩)
  have hPGL : (fun k ↦ RingHom.mapPGL (eisensteinToComplex t ht) (penroseGWXMatE k)
      (eisensteinToComplex_ne_zero t ht (penroseGWXMatE_det_ne_zero k))) =
      penroseGWXPGL t ht :=
    funext fun k ↦ (penroseGWXPGL_def t ht k).symm
  dsimp only at h; rw [hS, hPGL] at h; exact h

/-- **Lemma 3 (exact equality)**: $\mathrm{Aut}_{\widetilde{X}}(\mathbb{P}^1_{\mathbb{C}}) =
G_{\widetilde{X}}$. -/
theorem penroseAutWildeX_eq_range (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (stabSetPGL (penroseWildeXSet t ht) : Set PGL(2, ℂ)) = Set.range (penroseGWXPGL t ht) :=
  (penroseWildeX_stab_bundle t ht).1

/-- The 24 generators `penroseGWXPGL t ht` are pairwise distinct in $\mathrm{PGL}(2, \mathbb{C})$.
-/
theorem penroseGWXPGL_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseGWXPGL t ht) :=
  (penroseWildeX_stab_bundle t ht).2.1

/-- **Lemma 3 (group isomorphism)**: $\mathrm{Aut}_{\widetilde{X}}(\mathbb{P}^1_{\mathbb{C}})
\cong S_4$. -/
theorem penroseAutWildeX_iso_S4 (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Nonempty (stabSetPGL (penroseWildeXSet t ht) ≃* Equiv.Perm (Fin 4)) :=
  (penroseWildeX_stab_bundle t ht).2.2

/-- Every automorphism preserving $X$ also preserves $\widetilde{X} = X \cup X'$. -/
theorem penroseAutX_le_penroseAutWildeX (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    stabSetPGL (penroseXSet t ht) ≤ stabSetPGL (penroseWildeXSet t ht) := by
  intro γ hγ
  have hmem : γ ∈ (stabSetPGL (penroseXSet t ht) : Set PGL(2, ℂ)) := hγ
  rw [penroseAutX_eq_range t ht] at hmem
  obtain ⟨k, rfl⟩ := hmem
  have heq : penroseGXPGL t ht k = penroseGWXPGL t ht (Fin.castAdd 12 k) := by
    rw [penroseGXPGL_def, penroseGWXPGL_def]
    congr 1; exact (penroseGWXMatE_castAdd k).symm
  rw [heq]
  exact show penroseGWXPGL t ht (Fin.castAdd 12 k) ∈
      (stabSetPGL (penroseWildeXSet t ht) : Set PGL(2, ℂ)) from
    (penroseAutWildeX_eq_range t ht).symm ▸ ⟨Fin.castAdd 12 k, rfl⟩

/-- The explicit witness $f = \begin{pmatrix} -1 & 2t+1 \\ 1 & 1 \end{pmatrix}$ preserves
$\widetilde{X}$ while mapping $\infty \mapsto -1 \notin X$, showing $\mathrm{Aut}_X <
\mathrm{Aut}_{\widetilde{X}}$ on $\mathbb{P}^1_{\mathbb{C}}$. -/
theorem penroseWildeX_witness_not_mem_autX (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    let γ := penroseGWXPGL t ht ⟨12, by decide⟩
    γ ∈ stabSetPGL (penroseWildeXSet t ht) ∧ γ ∉ stabSetPGL (penroseXSet t ht) := by
  dsimp only
  set γ := penroseGWXPGL t ht ⟨12, by decide⟩
  have hmem : γ ∈ stabSetPGL (penroseWildeXSet t ht) :=
    show γ ∈ (stabSetPGL (penroseWildeXSet t ht) : Set PGL(2, ℂ)) from
      (penroseAutWildeX_eq_range t ht).symm ▸ ⟨⟨12, by decide⟩, rfl⟩
  refine ⟨hmem, fun hX ↦ ?_⟩
  have hact : γ • penroseXPt t ht 0 = penroseQuasiXPt t ht 1 := by
    dsimp only [γ]
    rw [penroseXPt_apply, penroseQuasiXPt_apply, penroseGWXPGL_def]
    refine pgl_action_on_ptOfVec ht _ (penroseGWXMatE_det_ne_zero ⟨12, by decide⟩)
      (penroseXE_ne_zero 0) (penroseQuasiXE_ne_zero 1) ?_
    rw [penroseGWXMatE_def, penroseXE_def, penroseQuasiXE_def]
    simp
  have himg : penroseQuasiXPt t ht 1 ∈ penroseXSet t ht := by
    rw [← hact]
    exact (mem_stabSetPGL_iff.mp hX (penroseXPt t ht 0)).mpr
      ((mem_penroseXSet_iff t ht _).mpr ⟨0, rfl⟩)
  exact (penroseXSet_disjoint_penroseQuasiXSet t ht).notMem_of_mem_left himg
    ((mem_penroseQuasiXSet_iff t ht _).mpr ⟨1, rfl⟩)

end Lemma3AutWildeX

/-! ### 5. Lemma 4: $\mathrm{Aut}_{\widetilde{Y}}(\mathbb{P}^1_{\mathbb{C}}) =
G_{\widetilde{Y}} \cong S_4$ -/

section Lemma4AutWildeY

/-- The 24 elements of $G_{\widetilde{Y}} \subseteq \mathrm{PGL}(2, \mathbb{C})$
(Section 4.2, Lemma 4). -/
noncomputable def penroseGWYPGL (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 24) : PGL(2, ℂ) :=
  RingHom.mapPGL (eisensteinToComplex t ht) (penroseGWYMatE k)
    (eisensteinToComplex_ne_zero t ht (penroseGWYMatE_det_ne_zero k))

/-- Unapplied definitional equality for `penroseGWYPGL`. -/
theorem penroseGWYPGL_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 24) :
    penroseGWYPGL t ht k = RingHom.mapPGL (eisensteinToComplex t ht) (penroseGWYMatE k)
      (eisensteinToComplex_ne_zero t ht (penroseGWYMatE_det_ne_zero k)) := by rfl

private lemma penroseWildeY_stab_bundle (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (stabSetPGL (penroseWildeYSet t ht) : Set PGL(2, ℂ)) = Set.range (penroseGWYPGL t ht) ∧
      Function.Injective (penroseGWYPGL t ht) ∧
      Nonempty (stabSetPGL (penroseWildeYSet t ht) ≃* Equiv.Perm (Fin 4)) := by
  have hinj : Function.Injective
      (fun j ↦ ptOfVec (eisensteinToComplex t ht)
        (penroseWildeYE j).1 (penroseWildeYE j).2) := by
    simpa only [← penroseWildeYPt_apply] using penroseWildeYPt_injective t ht
  have hS : Set.range (fun j ↦ ptOfVec (eisensteinToComplex t ht)
      (penroseWildeYE j).1 (penroseWildeYE j).2) = penroseWildeYSet t ht := by
    ext z; simp [penroseWildeYPt_apply]
  have h := eightPoint_stab_bundle t ht penroseWildeYE penroseWildeYE_ne_zero hinj
    0 1 2 (by decide) (by decide) (by decide)
    penroseGWYMatE penroseGWYMatE_det_ne_zero penroseGWYMatE_preserves
    penroseWildeYBlock penroseWildeYBlock_castAdd
    (fun k ↦ penroseGWYMatE_block_compat k)
    (fun hne ↦ penroseGWYMatE_block_inj hne)
    (fun h01 h02 h12 ↦ ⟨_, penroseWildeY_triple_classify h01 h02 h12⟩)
  have hPGL : (fun k ↦ RingHom.mapPGL (eisensteinToComplex t ht) (penroseGWYMatE k)
      (eisensteinToComplex_ne_zero t ht (penroseGWYMatE_det_ne_zero k))) =
      penroseGWYPGL t ht :=
    funext fun k ↦ (penroseGWYPGL_def t ht k).symm
  dsimp only at h; rw [hS, hPGL] at h; exact h

/-- **Lemma 4 (exact equality)**: $\mathrm{Aut}_{\widetilde{Y}}(\mathbb{P}^1_{\mathbb{C}}) =
G_{\widetilde{Y}}$. -/
theorem penroseAutWildeY_eq_range (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (stabSetPGL (penroseWildeYSet t ht) : Set PGL(2, ℂ)) = Set.range (penroseGWYPGL t ht) :=
  (penroseWildeY_stab_bundle t ht).1

/-- The 24 generators `penroseGWYPGL t ht` are pairwise distinct in $\mathrm{PGL}(2, \mathbb{C})$.
-/
theorem penroseGWYPGL_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseGWYPGL t ht) :=
  (penroseWildeY_stab_bundle t ht).2.1

/-- **Lemma 4 (group isomorphism)**: $\mathrm{Aut}_{\widetilde{Y}}(\mathbb{P}^1_{\mathbb{C}})
\cong S_4$. -/
theorem penroseAutWildeY_iso_S4 (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Nonempty (stabSetPGL (penroseWildeYSet t ht) ≃* Equiv.Perm (Fin 4)) :=
  (penroseWildeY_stab_bundle t ht).2.2

/-- Every automorphism preserving $Y$ also preserves $\widetilde{Y} = Y \cup Y'$. -/
theorem penroseAutY_le_penroseAutWildeY (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    stabSetPGL (penroseYSet t ht) ≤ stabSetPGL (penroseWildeYSet t ht) := by
  intro γ hγ
  have hmem : γ ∈ (stabSetPGL (penroseYSet t ht) : Set PGL(2, ℂ)) := hγ
  rw [penroseAutY_eq_range t ht] at hmem
  obtain ⟨k, rfl⟩ := hmem
  have heq : penroseGYPGL t ht k = penroseGWYPGL t ht (Fin.castAdd 12 k) := by
    rw [penroseGYPGL_def, penroseGWYPGL_def]
    congr 1; exact (penroseGWYMatE_castAdd k).symm
  rw [heq]
  exact show penroseGWYPGL t ht (Fin.castAdd 12 k) ∈
      (stabSetPGL (penroseWildeYSet t ht) : Set PGL(2, ℂ)) from
    (penroseAutWildeY_eq_range t ht).symm ▸ ⟨Fin.castAdd 12 k, rfl⟩

end Lemma4AutWildeY

/-! ### 6. Corollary 2: $\mathrm{Aut}_{L \cap (\mathcal{P} \cup \mathcal{Q})}(L) \cong S_4$ -/

section Corollary2

/-- **Corollary 2** (Section 4.2): for every line $L_i \in \mathcal{L}$ of the Penrose
configuration, the projective stabilizer of $L_i \cap (\mathcal{P} \cup \mathcal{Q})$ is
isomorphic to $S_4$. -/
theorem penroseLineStab_union_iso_S4 (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) :
    Nonempty (projLineStab (penroseLine t ht i)
      (penrose40Set t ht ∪ quasiPenrose40Set t ht) ≃* Equiv.Perm (Fin 4)) := by
  have hmem_iff (z : OnePoint ℂ) :
      Projectivization.map (penroseLine t ht i).coe.submodule.subtype
          (Submodule.subtype_injective _) ((penroseParamLine t ht i).paramEquiv z) ∈
          penrose40Set t ht ∪ quasiPenrose40Set t ht ↔
        z ∈ (if i.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht) := by
    rw [← projLineEmbed_eq_map, penroseLine_inter_doublePenrose_param]
  let e₁ : projLineStab (penroseLine t ht i) (penrose40Set t ht ∪ quasiPenrose40Set t ht) ≃*
      stabSetPGL (if i.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht) :=
    { toFun := fun f ↦ ⟨vertexGroupEquivPGL (penroseParamLine t ht i) f.1, by
        rw [mem_stabSetPGL_iff, vertexGroupEquivPGL_apply]; intro z
        have hf := (mem_projLineStab_iff _ _ _).mp f.2
          ((penroseParamLine t ht i).paramEquiv ((homToPGL f.1)⁻¹ • z))
        rw [← homToPGL_apply, smul_inv_smul, hmem_iff, hmem_iff] at hf
        exact hf.symm⟩
      invFun := fun γ ↦ ⟨(vertexGroupEquivPGL (penroseParamLine t ht i)).symm γ.1, by
        rw [mem_projLineStab_iff]; intro P
        obtain ⟨z, rfl⟩ := (penroseParamLine t ht i).paramEquiv.surjective P
        rw [← homToPGL_apply, homToPGL_vertexGroupEquivPGL_symm, hmem_iff, hmem_iff]
        exact mem_stabSetPGL_iff.mp (inv_mem γ.2) z⟩
      left_inv := fun f ↦ Subtype.ext
        ((vertexGroupEquivPGL (penroseParamLine t ht i)).symm_apply_apply f.1)
      right_inv := fun γ ↦ Subtype.ext
        ((vertexGroupEquivPGL (penroseParamLine t ht i)).apply_symm_apply γ.1)
      map_mul' := fun f g ↦ Subtype.ext
        (map_mul (vertexGroupEquivPGL (penroseParamLine t ht i)) f.1 g.1) }
  let castStab {S T : Set (OnePoint ℂ)} (hST : S = T) :
      stabSetPGL S ≃* stabSetPGL T :=
    { toFun := fun γ ↦ ⟨γ.1, hST ▸ γ.2⟩
      invFun := fun γ ↦ ⟨γ.1, hST.symm ▸ γ.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  by_cases hi : i.1 < 8
  · obtain ⟨e₂⟩ := penroseAutWildeX_iso_S4 t ht
    exact ⟨(e₁.trans (castStab (by simp only [hi, ↓reduceIte]))).trans e₂⟩
  · obtain ⟨e₂⟩ := penroseAutWildeY_iso_S4 t ht
    exact ⟨(e₁.trans (castStab (by simp only [hi, ↓reduceIte]))).trans e₂⟩

end Corollary2

/-! ### 7. Theorem `PS4` and Proposition: $\mathrm{Aut}_{(\mathcal{L}, \Pi)} \cong S_4$ -/

section TheoremPS4

private lemma wildePts_mem_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) (z : OnePoint ℂ) :
    z ∈ (if i.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht) ↔
      ∃ j : Fin 8,
        ptOfVec (eisensteinToComplex t ht)
          ((if i.1 < 8 then penroseWildeXE else penroseWildeYE) j).1
          ((if i.1 < 8 then penroseWildeXE else penroseWildeYE) j).2 = z := by
  by_cases hi : i.1 < 8 <;>
    simp only [hi, ↓reduceIte, mem_penroseWildeXSet_iff, mem_penroseWildeYSet_iff,
      penroseWildeXPt_apply, penroseWildeYPt_apply]

private lemma penrose_sig_invariant_lt (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {a b c : Fin 10} (hab : a ≠ b) (hbc : b ≠ c) (hac : a < c) :
    ∀ z ∈ (if a.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht),
      (penroseParamLine t ht a).signaturePGL
          (penroseParamLine t ht b)
          (penroseParamLine t ht c)
          (penroseLines_pairwise_skew t ht a b hab)
          (penroseLines_pairwise_skew t ht b c hbc) • z ∈
        (if c.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht) := by
  intro z hz
  rw [wildePts_mem_iff] at hz ⊢
  obtain ⟨j, rfl⟩ := hz
  have hdetE : (penroseSigMatE a b c).det ≠ 0 := fun h0 ↦ by
    have hc := congrArg (eisensteinToComplex t ht) h0
    rw [RingHom.map_det, map_zero] at hc
    change ((penroseSigMatE a b c).map (eisensteinToComplex t ht)).det = 0 at hc
    rw [← penroseParamLine_signatureMatrix] at hc
    exact ((signatureMatrix_det_ne_zero_iff _ _ _).mpr
      ⟨penroseLines_pairwise_skew t ht a b hab,
        penroseLines_pairwise_skew t ht b c hbc⟩) hc
  have hsig : (penroseParamLine t ht a).signaturePGL
        (penroseParamLine t ht b)
        (penroseParamLine t ht c)
        (penroseLines_pairwise_skew t ht a b hab)
        (penroseLines_pairwise_skew t ht b c hbc) =
      RingHom.mapPGL (eisensteinToComplex t ht) (penroseSigMatE a b c)
        (eisensteinToComplex_ne_zero t ht hdetE) := by
    rw [ParamLine.signaturePGL_def, RingHom.mapPGL_def, pglOfMat_def]
    congr 1; exact Units.ext (penroseParamLine_signatureMatrix t ht a b c)
  obtain ⟨k, hk⟩ := penrose_sig_invariant_lt_E hab hbc hac j
  rw [hsig]
  exact ⟨k, (pgl_action_on_ptOfVec ht _ hdetE (wildePtsE_ne_zero a j)
    (wildePtsE_ne_zero c k) hk).symm⟩

private lemma set_image_smul_eq {S₁ S₂ : Set (OnePoint ℂ)} (hfin : S₂.Finite)
    (hcard : S₁.ncard = S₂.ncard) (γ : PGL(2, ℂ))
    (hfwd : ∀ w ∈ S₁, γ • w ∈ S₂) (z : OnePoint ℂ) : γ • z ∈ S₂ ↔ z ∈ S₁ := by
  have himg : (fun w ↦ γ • w) '' S₁ = S₂ := Set.eq_of_subset_of_ncard_le
    (by rintro _ ⟨w, hw, rfl⟩; exact hfwd w hw)
    (by rw [Set.ncard_image_of_injective _ (MulAction.injective γ), hcard]) hfin
  refine ⟨fun hmem ↦ ?_, hfwd z⟩
  obtain ⟨w, hw, hwz⟩ := himg ▸ hmem
  rwa [← MulAction.injective γ hwz]

private lemma penrose_sig_preserves_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (a b c : Fin 10) (hab : a ≠ b) (hbc : b ≠ c) (z : OnePoint ℂ) :
    (penroseParamLine t ht a).signaturePGL
        (penroseParamLine t ht b)
        (penroseParamLine t ht c)
        (penroseLines_pairwise_skew t ht a b hab)
        (penroseLines_pairwise_skew t ht b c hbc) • z ∈
      (if c.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht) ↔
      z ∈ (if a.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht) := by
  set γ := (penroseParamLine t ht a).signaturePGL
    (penroseParamLine t ht b) (penroseParamLine t ht c)
    (penroseLines_pairwise_skew t ht a b hab)
    (penroseLines_pairwise_skew t ht b c hbc)
  set Sa := if a.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht
  set Sc := if c.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht
  have hfin : ∀ i : Fin 10,
      (if i.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht).Finite := by
    intro i; by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte] <;>
      [exact penroseWildeXSet_finite t ht; exact penroseWildeYSet_finite t ht]
  have hcard : Sa.ncard = Sc.ncard := by
    have h8 : ∀ i : Fin 10,
        (if i.1 < 8 then penroseWildeXSet t ht else penroseWildeYSet t ht).ncard = 8 := by
      intro i; by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte] <;>
        [exact penroseWildeX_card_eight t ht; exact penroseWildeY_card_eight t ht]
    exact (h8 a).trans (h8 c).symm
  rcases lt_trichotomy a c with hac | rfl | hca
  · exact set_image_smul_eq (hfin c) hcard γ (penrose_sig_invariant_lt t ht hab hbc hac) z
  · have hγ1 : γ = 1 := by
      dsimp only [γ]; rw [← homToPGL_lineProjHom, lineProjHom_self, homToPGL_id]
    simp [hγ1, Sa, Sc]
  · have hγinv : γ⁻¹ = (penroseParamLine t ht c).signaturePGL
        (penroseParamLine t ht b) (penroseParamLine t ht a)
        (penroseLines_pairwise_skew t ht c b hbc.symm)
        (penroseLines_pairwise_skew t ht b a hab.symm) := by
      dsimp only [γ]
      rw [← homToPGL_lineProjHom, ← homToPGL_lineProjHom, ← homToPGL_inv, lineProjHom_symm]
    have hinv := set_image_smul_eq (hfin a) hcard.symm γ⁻¹
      (fun w hw ↦ hγinv ▸ penrose_sig_invariant_lt t ht hbc.symm hab.symm hca w hw) (γ • z)
    simpa using hinv.symm

/-- Every simple projection in `penroseLineSet t ht` maps $(\mathcal{P} \cup \mathcal{Q}) \cap
L_1$ bijectively onto $(\mathcal{P} \cup \mathcal{Q}) \cap L_3$. -/
theorem penrose_simple_preserves_double (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {L₁ L₃ : ProjLine ℂ} {f : L₁ ⟶ L₃} (hf : IsSimpleMorphism (penroseLineSet t ht) f)
    (P : ℙ ℂ L₁.coe.submodule) :
    Projectivization.map L₁.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        penrose40Set t ht ∪ quasiPenrose40Set t ht ↔
      Projectivization.map L₃.coe.submodule.subtype (Submodule.subtype_injective _) (f.toEquiv P) ∈
        penrose40Set t ht ∪ quasiPenrose40Set t ht := by
  rw [isSimpleMorphism_iff] at hf
  rcases hf with ⟨hL₁, hL₃, L₂, hL₂, _, _, _, h₁₂, h₂₃, rfl⟩
  obtain ⟨a, rfl⟩ := (mem_penroseLineSet_iff t ht L₁).mp hL₁
  obtain ⟨b, rfl⟩ := (mem_penroseLineSet_iff t ht L₂).mp hL₂
  obtain ⟨c, rfl⟩ := (mem_penroseLineSet_iff t ht L₃).mp hL₃
  have hab : a ≠ b := fun h ↦ h₁₂.ne (congrArg (penroseLine t ht) h)
  have hbc : b ≠ c := fun h ↦ h₂₃.ne (congrArg (penroseLine t ht) h)
  obtain ⟨z, rfl⟩ := (penroseParamLine t ht a).paramEquiv.surjective P
  rw [← projLineEmbed_eq_map, ← projLineEmbed_eq_map, lineProjHom_paramEquiv,
    penroseLine_inter_doublePenrose_param, penroseLine_inter_doublePenrose_param]
  exact (penrose_sig_preserves_iff t ht a b c hab hbc z).symm

private def penrosePreservingSubgroupoid (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Subgroupoid (ProjLine ℂ) where
  arrows L₁ L₃ := {f : L₁ ⟶ L₃ | ∀ P : ℙ ℂ L₁.coe.submodule,
    Projectivization.map L₁.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        penrose40Set t ht ∪ quasiPenrose40Set t ht ↔
      Projectivization.map L₃.coe.submodule.subtype (Submodule.subtype_injective _) (f.toEquiv P) ∈
        penrose40Set t ht ∪ quasiPenrose40Set t ht}
  inv {L₁ L₃} f hf P := by
    have h := hf ((inv f).toEquiv P); simpa [ProjLineHom.inv_toEquiv] using h.symm
  mul hf _ hg P := (hf P).trans (hg _)

/-- Every morphism in `lineConfigSubgroupoid (penroseLineSet t ht)` preserves
$\mathcal{P} \cup \mathcal{Q}$. -/
theorem penroseGroupoid_preserves_double (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {L₁ L₃ : ProjLine ℂ} {f : L₁ ⟶ L₃}
    (hf : f ∈ (lineConfigSubgroupoid (penroseLineSet t ht)).arrows L₁ L₃)
    (P : ℙ ℂ L₁.coe.submodule) :
    Projectivization.map L₁.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        penrose40Set t ht ∪ quasiPenrose40Set t ht ↔
      Projectivization.map L₃.coe.submodule.subtype (Submodule.subtype_injective _) (f.toEquiv P) ∈
        penrose40Set t ht ∪ quasiPenrose40Set t ht := by
  have hle : lineConfigSubgroupoid (penroseLineSet t ht) ≤
      penrosePreservingSubgroupoid t ht := by
    refine lineConfigSubgroupoid_le (fun L _ P ↦ by simp) ?_
    intro L₁ L₂ L₃ hL₁ hL₂ hL₃ h₁₂ h₂₃ P
    by_cases h13 : L₁ = L₃
    · subst h13; rw [lineProjHom_self h₁₂]; simp
    · exact penrose_simple_preserves_double t ht
        (isSimpleMorphism_lineProjHom hL₁ hL₂ hL₃ h₁₂ h₂₃ h13) P
  exact (Subgroupoid.le_iff _ _).mp hle hf P

/-- Every morphism in `lineConfigDistinctSubgroupoid (penroseLineSet t ht)` preserves
$\mathcal{P} \cup \mathcal{Q}$. -/
theorem penroseDistinctGroupoid_preserves_double (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {L₁ L₃ : ProjLine ℂ} {f : L₁ ⟶ L₃}
    (hf : f ∈ (lineConfigDistinctSubgroupoid (penroseLineSet t ht)).arrows L₁ L₃)
    (P : ℙ ℂ L₁.coe.submodule) :
    Projectivization.map L₁.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        penrose40Set t ht ∪ quasiPenrose40Set t ht ↔
      Projectivization.map L₃.coe.submodule.subtype (Submodule.subtype_injective _) (f.toEquiv P) ∈
        penrose40Set t ht ∪ quasiPenrose40Set t ht :=
  penroseGroupoid_preserves_double t ht
    ((Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le _) hf) P

/-- The distinct-triple full Penrose groupoid $(\mathcal{L}, \Pi^*)$ is connected. -/
theorem penroseDistinctGroupoid_connected (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    IsConnectedGroupoid ↑(lineConfigDistinctSubgroupoid (penroseLineSet t ht)).objs := by
  rw [isConnectedGroupoid_iff]
  rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  rw [mem_lineConfigDistinctSubgroupoid_objs_iff, mem_penroseLineSet_iff] at hL₁ hL₂
  obtain ⟨a, rfl⟩ := hL₁
  obtain ⟨b, rfl⟩ := hL₂
  by_cases hab : a = b
  · subst hab; exact ⟨𝟙 _⟩
  · let m : Fin 10 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
    have hma : a ≠ m := by fin_cases a <;> fin_cases b <;> decide
    have hmb : m ≠ b := by fin_cases a <;> fin_cases b <;> decide
    have h12 := penroseLines_pairwise_skew t ht a m hma
    have h23 := penroseLines_pairwise_skew t ht m b hmb
    exact ⟨⟨lineProjHom h12 h23,
      lineProjHom_mem_lineConfigDistinctSubgroupoid
        ((mem_penroseLineSet_iff t ht _).mpr ⟨a, rfl⟩)
        ((mem_penroseLineSet_iff t ht _).mpr ⟨m, rfl⟩)
        ((mem_penroseLineSet_iff t ht _).mpr ⟨b, rfl⟩) h12 h23
        ((penroseLines_injective t ht).ne hab)⟩⟩

/-- The full Penrose groupoid $(\mathcal{L}, \Pi)$ is connected. -/
theorem penroseGroupoid_connected (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    IsConnectedGroupoid ↑(lineConfigSubgroupoid (penroseLineSet t ht)).objs := by
  rw [isConnectedGroupoid_iff]
  rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  rw [mem_lineConfigSubgroupoid_objs_iff] at hL₁ hL₂
  obtain ⟨⟨f, hf⟩⟩ := isConnectedGroupoid_iff.mp (penroseDistinctGroupoid_connected t ht)
    ⟨L₁, (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr hL₁⟩
    ⟨L₂, (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr hL₂⟩
  exact ⟨⟨f, (Subgroupoid.le_iff _ _).mp
    (lineConfigDistinctSubgroupoid_le (penroseLineSet t ht)) hf⟩⟩

/-- The explicit loop $\pi(L_2, L_4, L_0) \circ \pi(L_0, L_1, L_2)$ (Section 4.2) has signature
proportional (by $9$) to $\begin{pmatrix} -1 & 1 \\ 1 & -2t - 1 \end{pmatrix}$ in
$\mathrm{PGL}(2, \mathbb{C})$. -/
theorem ps4_gen_signature (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseParamLine t ht 2).signaturePGL (penroseParamLine t ht 4) (penroseParamLine t ht 0)
        (penroseLines_pairwise_skew t ht 2 4 (by decide))
        (penroseLines_pairwise_skew t ht 4 0 (by decide)) *
      (penroseParamLine t ht 0).signaturePGL (penroseParamLine t ht 1) (penroseParamLine t ht 2)
        (penroseLines_pairwise_skew t ht 0 1 (by decide))
        (penroseLines_pairwise_skew t ht 1 2 (by decide)) =
      RingHom.mapPGL (eisensteinToComplex t ht) ps4GenMatE
        (eisensteinToComplex_ne_zero t ht ps4GenMatE_det_ne_zero) := by
  rw [ParamLine.signaturePGL_def, ParamLine.signaturePGL_def, RingHom.mapPGL_def,
    ← pglOfMat_def, ← pglOfMat_def, pglOfMat_mul, pglOfMat_eq_iff]
  refine ⟨(1 / 9 : ℂ), by norm_num, ?_⟩
  have hmul : (penroseParamLine t ht 2).signatureMatrix
        (penroseParamLine t ht 4) (penroseParamLine t ht 0) *
      (penroseParamLine t ht 0).signatureMatrix
        (penroseParamLine t ht 1) (penroseParamLine t ht 2) =
      (9 : ℂ) • ps4GenMatE.map (eisensteinToComplex t ht) := by
    rw [penroseParamLine_signatureMatrix, penroseParamLine_signatureMatrix, ← Matrix.map_mul,
      ps4_gen_mat_eq]
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  rw [hmul, smul_smul]; norm_num

private theorem ps4_vertexGroup_iso_S4_of_le (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {S : Subgroupoid (ProjLine ℂ)} (hS : S ≤ lineConfigSubgroupoid (penroseLineSet t ht))
    (h₀ : penroseLine t ht 0 ∈ S.objs)
    (hgen3 : lineProjHom (penroseLines_pairwise_skew t ht 0 2 (by decide))
          (penroseLines_pairwise_skew t ht 2 4 (by decide)) ≫
        lineProjHom (penroseLines_pairwise_skew t ht 4 6 (by decide))
          (penroseLines_pairwise_skew t ht 6 0 (by decide)) ∈
        S.arrows (penroseLine t ht 0) (penroseLine t ht 0))
    (hgen2 : lineProjHom (penroseLines_pairwise_skew t ht 0 2 (by decide))
          (penroseLines_pairwise_skew t ht 2 4 (by decide)) ≫
        lineProjHom (penroseLines_pairwise_skew t ht 4 8 (by decide))
          (penroseLines_pairwise_skew t ht 8 0 (by decide)) ≫
        lineProjHom (penroseLines_pairwise_skew t ht 0 2 (by decide))
          (penroseLines_pairwise_skew t ht 2 4 (by decide)) ≫
        lineProjHom (penroseLines_pairwise_skew t ht 4 6 (by decide))
          (penroseLines_pairwise_skew t ht 6 0 (by decide)) ∈
        S.arrows (penroseLine t ht 0) (penroseLine t ht 0))
    (hgen_ps4 : lineProjHom (penroseLines_pairwise_skew t ht 0 1 (by decide))
          (penroseLines_pairwise_skew t ht 1 2 (by decide)) ≫
        lineProjHom (penroseLines_pairwise_skew t ht 2 4 (by decide))
          (penroseLines_pairwise_skew t ht 4 0 (by decide)) ∈
        S.arrows (penroseLine t ht 0) (penroseLine t ht 0)) :
    Nonempty (((⟨penroseLine t ht 0, h₀⟩ : S.objs) ⟶ ⟨penroseLine t ht 0, h₀⟩) ≃*
      Equiv.Perm (Fin 4)) := by
  let v₀ : S.objs := ⟨penroseLine t ht 0, h₀⟩
  let toStab : (v₀ ⟶ v₀) →* stabSetPGL (penroseWildeXSet t ht) :=
    { toFun := fun f ↦ ⟨vertexGroupToPGL (penroseParamLine t ht 0) f.1, by
        rw [mem_stabSetPGL_iff]; intro z
        have hpres := penroseGroupoid_preserves_double t ht
          ((Subgroupoid.le_iff _ _).mp hS f.2)
          ((penroseParamLine t ht 0).paramEquiv ((homToPGL f.1)⁻¹ • z))
        dsimp only [v₀] at hpres
        rw [← projLineEmbed_eq_map, ← projLineEmbed_eq_map, ← homToPGL_apply f.1,
          smul_inv_smul, penroseLine_inter_doublePenrose_param,
          penroseLine_inter_doublePenrose_param] at hpres
        have hlt : (0 : Fin 10).1 < 8 := by decide
        simp only [hlt, ↓reduceIte] at hpres
        simpa only [vertexGroupToPGL_apply] using hpres⟩
      map_one' := Subtype.ext (vertexGroupToPGL (penroseParamLine t ht 0)).map_one
      map_mul' := fun f g ↦
        Subtype.ext ((vertexGroupToPGL (penroseParamLine t ht 0)).map_mul f.1 g.1) }
  obtain ⟨eS4⟩ := penroseAutWildeX_iso_S4 t ht
  let φ : (v₀ ⟶ v₀) →* Equiv.Perm (Fin 4) := eS4.toMonoidHom.comp toStab
  have hφ_inj : Function.Injective φ := eS4.injective.comp fun _ _ h ↦
    Subtype.ext (vertexGroupToPGL_injective (penroseParamLine t ht 0) (congrArg Subtype.val h))
  let g₃ : v₀ ⟶ v₀ := ⟨_, hgen3⟩
  let g₂ : v₀ ⟶ v₀ := ⟨_, hgen2⟩
  let g_ps4 : v₀ ⟶ v₀ := ⟨_, hgen_ps4⟩
  have h3_val : (toStab g₃ : PGL(2, ℂ)) =
      (RingHom.mapPGL (eisensteinToComplex t ht) halfGen3MatE
        (eisensteinToComplex_ne_zero t ht halfGen3MatE_det_ne_zero))⁻¹ := by
    change vertexGroupToPGL (penroseParamLine t ht 0) (lineProjHom _ _ ≫ lineProjHom _ _) = _
    rw [vertexGroupToPGL_apply, homToPGL_comp, homToPGL_lineProjHom, homToPGL_lineProjHom,
      halfPenrose_gen3_signature]
  have h2_val : (toStab g₂ : PGL(2, ℂ)) =
      (RingHom.mapPGL (eisensteinToComplex t ht) halfGen2MatE
        (eisensteinToComplex_ne_zero t ht halfGen2MatE_det_ne_zero))⁻¹ := by
    change vertexGroupToPGL (penroseParamLine t ht 0)
      (lineProjHom _ _ ≫ lineProjHom _ _ ≫ lineProjHom _ _ ≫ lineProjHom _ _) = _
    simp only [vertexGroupToPGL_apply, homToPGL_comp, homToPGL_lineProjHom]
    rw [halfPenrose_gen2_signature]
  have hps4_val : (toStab g_ps4 : PGL(2, ℂ)) =
      (RingHom.mapPGL (eisensteinToComplex t ht) ps4GenMatE
        (eisensteinToComplex_ne_zero t ht ps4GenMatE_det_ne_zero))⁻¹ := by
    change vertexGroupToPGL (penroseParamLine t ht 0) (lineProjHom _ _ ≫ lineProjHom _ _) = _
    rw [vertexGroupToPGL_apply, homToPGL_comp, homToPGL_lineProjHom, homToPGL_lineProjHom,
      ps4_gen_signature]
  have hmem_half {a b c : Fin 10}
      (ha : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8)
      (hb : b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8)
      (hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8)
      (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      lineProjHom (penroseLines_pairwise_skew t ht a b hab)
          (penroseLines_pairwise_skew t ht b c hbc) ∈
        (lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)).arrows
          (penroseLine t ht a) (penroseLine t ht c) :=
    let mh {x : Fin 10} (hx : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8) :
        penroseLine t ht x ∈ halfPenroseLineSet t ht := by
      rw [mem_halfPenroseLineSet_iff]; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
    lineProjHom_mem_lineConfigDistinctSubgroupoid (mh ha) (mh hb) (mh hc)
      (penroseLines_pairwise_skew t ht a b hab) (penroseLines_pairwise_skew t ht b c hbc)
      ((penroseLines_injective t ht).ne hac)
  have h_half_pres {f : penroseLine t ht 0 ⟶ penroseLine t ht 0}
      (hf : f ∈ (lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)).arrows
        (penroseLine t ht 0) (penroseLine t ht 0)) :
      vertexGroupToPGL (penroseParamLine t ht 0) f ∈ stabSetPGL (penroseXSet t ht) := by
    rw [mem_stabSetPGL_iff]; intro z
    have hpres := halfPenroseDistinctGroupoid_preserves_20Set t ht hf
      ((penroseParamLine t ht 0).paramEquiv ((homToPGL f)⁻¹ • z))
    have hli (w : OnePoint ℂ) := halfPenroseLine_inter_iff t ht 0 w
    rw [halfPenroseIdx_zero] at hli
    rw [← projLineEmbed_eq_map, ← projLineEmbed_eq_map, ← homToPGL_apply f, smul_inv_smul,
      hli, hli] at hpres
    have hlt : (0 : Fin 10).1 < 8 := by decide
    simp only [hlt, ↓reduceIte] at hpres
    simpa only [vertexGroupToPGL_apply] using hpres
  let Shalf := lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)
  have hg3_half : (toStab g₃ : PGL(2, ℂ)) ∈ stabSetPGL (penroseXSet t ht) :=
    h_half_pres (Shalf.mul (hmem_half (Or.inl rfl) (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inl rfl))) (by decide) (by decide) (by decide))
      (hmem_half (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        (Or.inl rfl) (by decide) (by decide) (by decide)))
  have hg2_half : (toStab g₂ : PGL(2, ℂ)) ∈ stabSetPGL (penroseXSet t ht) :=
    h_half_pres (Shalf.mul (hmem_half (Or.inl rfl) (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inl rfl))) (by decide) (by decide) (by decide))
      (Shalf.mul (hmem_half (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          (Or.inl rfl) (by decide) (by decide) (by decide))
        (Shalf.mul (hmem_half (Or.inl rfl) (Or.inr (Or.inl rfl))
            (Or.inr (Or.inr (Or.inl rfl))) (by decide) (by decide) (by decide))
          (hmem_half (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            (Or.inl rfl) (by decide) (by decide) (by decide)))))
  let k₃X : stabSetPGL (penroseXSet t ht) := ⟨(toStab g₃ : PGL(2, ℂ)), hg3_half⟩
  let k₂X : stabSetPGL (penroseXSet t ht) := ⟨(toStab g₂ : PGL(2, ℂ)), hg2_half⟩
  obtain ⟨eA4⟩ := penroseAutX_iso_A4 t ht
  have hk₃1 : eA4 k₃X ≠ 1 := fun h ↦ by
    have h1 : (k₃X : PGL(2, ℂ)) = 1 := congrArg (fun x : stabSetPGL (penroseXSet t ht) ↦
      (x : PGL(2, ℂ))) (eA4.injective (h.trans (map_one eA4).symm))
    change (toStab g₃ : PGL(2, ℂ)) = 1 at h1
    rw [h3_val, inv_eq_one,
      RingHom.mapPGL_eq_one_iff _ (eisensteinToComplex_injective t ht)] at h1
    exact (by rw [halfGen3MatE_def]; simp : halfGen3MatE 0 1 ≠ 0) h1.1
  have hk₃3 : eA4 k₃X ^ 3 = 1 := by
    rw [← map_pow]; refine (map_eq_one_iff eA4 eA4.injective).mpr (Subtype.ext ?_)
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    change (toStab g₃ : PGL(2, ℂ)) ^ 3 = 1
    rw [h3_val, inv_pow, inv_eq_one, RingHom.mapPGL_pow,
      RingHom.mapPGL_eq_one_iff _ (eisensteinToComplex_injective t ht), halfGen3MatE_pow_three]
    exact ⟨rfl, rfl, rfl⟩
  have hk₂1 : eA4 k₂X ≠ 1 := fun h ↦ by
    have h1 : (k₂X : PGL(2, ℂ)) = 1 := congrArg (fun x : stabSetPGL (penroseXSet t ht) ↦
      (x : PGL(2, ℂ))) (eA4.injective (h.trans (map_one eA4).symm))
    change (toStab g₂ : PGL(2, ℂ)) = 1 at h1
    rw [h2_val, inv_eq_one,
      RingHom.mapPGL_eq_one_iff _ (eisensteinToComplex_injective t ht)] at h1
    have hb : (halfGen2MatE 0 1).im = (0 : EisensteinInt).im := congrArg QuadraticAlgebra.im h1.1
    rw [halfGen2MatE_def] at hb; simp at hb
  have hk₂2 : eA4 k₂X ^ 2 = 1 := by
    rw [← map_pow]; refine (map_eq_one_iff eA4 eA4.injective).mpr (Subtype.ext ?_)
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    change (toStab g₂ : PGL(2, ℂ)) ^ 2 = 1
    rw [h2_val, inv_pow, inv_eq_one, RingHom.mapPGL_pow,
      RingHom.mapPGL_eq_one_iff _ (eisensteinToComplex_injective t ht), halfGen2MatE_sq]
    exact ⟨by simp, by simp, by simp⟩
  let H_half : Subgroup (stabSetPGL (penroseXSet t ht)) := Subgroup.closure {k₃X, k₂X}
  have hH_half_top : H_half = ⊤ := by
    have hmap : H_half.map eA4.toMonoidHom = ⊤ := by
      rw [MonoidHom.map_closure, Set.image_pair]
      exact subgroup_alternatingGroup_fin_four_eq_top_of_orders
        (Subgroup.subset_closure (by simp)) hk₂1 hk₂2
        (Subgroup.subset_closure (by simp)) hk₃1 hk₃3
    rw [eq_top_iff]; intro x _
    have hx : eA4 x ∈ H_half.map eA4.toMonoidHom := hmap ▸ Subgroup.mem_top _
    obtain ⟨y, hy, hyx⟩ := hx
    exact eA4.injective hyx ▸ hy
  let K : Subgroup (stabSetPGL (penroseWildeXSet t ht)) :=
    Subgroup.closure {toStab g₃, toStab g₂}
  have hK_map_eq : K.map (stabSetPGL (penroseWildeXSet t ht)).subtype =
      H_half.map (stabSetPGL (penroseXSet t ht)).subtype := by
    simp only [K, H_half, MonoidHom.map_closure, Set.image_pair]; rfl
  have hK_card : Nat.card K = 12 := by
    have hc1 : Nat.card K = Nat.card (K.map (stabSetPGL (penroseWildeXSet t ht)).subtype) :=
      Nat.card_congr (Subgroup.equivMapOfInjective K _ (Subgroup.subtype_injective _)).toEquiv
    have hc2 : Nat.card H_half = Nat.card (H_half.map (stabSetPGL (penroseXSet t ht)).subtype) :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective H_half _ (Subgroup.subtype_injective _)).toEquiv
    have hcX : Nat.card H_half = 12 := by
      rw [hH_half_top, Subgroup.card_top, Nat.card_congr eA4.toEquiv,
        alternatingGroup.card_of_card_eq_four (by simp)]
    rw [hc1, hK_map_eq, ← hc2, hcX]
  let H₀ : Subgroup (Equiv.Perm (Fin 4)) := K.map eS4.toMonoidHom
  have hH₀_le : H₀ ≤ φ.range := by
    intro σ ⟨k, hk, hσ⟩
    have hk_le : K ≤ toStab.range :=
      (Subgroup.closure_le _).mpr (by rintro _ (rfl | rfl) <;> [exact ⟨g₃, rfl⟩; exact ⟨g₂, rfl⟩])
    obtain ⟨g, rfl⟩ := hk_le hk
    exact ⟨g, hσ⟩
  have hH₀_card : Nat.card H₀ = 12 := by
    have hc : Nat.card K = Nat.card H₀ :=
      Nat.card_congr (Subgroup.equivMapOfInjective K eS4.toMonoidHom eS4.injective).toEquiv
    omega
  have hH₀_alt : H₀ = alternatingGroup (Fin 4) := by
    apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    have hm := Subgroup.index_mul_card H₀
    have hs4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_perm, Nat.card_fin]; decide
    rw [hH₀_card, hs4] at hm; omega
  have hps4_not_alt : φ g_ps4 ∉ alternatingGroup (Fin 4) := by
    intro hmem
    rw [← hH₀_alt] at hmem
    obtain ⟨k, hk, hke⟩ := hmem
    have hkeq : k = toStab g_ps4 := eS4.injective hke
    have hps4_in_K : (toStab g_ps4 : PGL(2, ℂ)) ∈
        H_half.map (stabSetPGL (penroseXSet t ht)).subtype := by
      rw [← hK_map_eq, ← hkeq]; exact ⟨k, hk, rfl⟩
    obtain ⟨x, _, hx⟩ := hps4_in_K
    have hX : RingHom.mapPGL (eisensteinToComplex t ht) ps4GenMatE
        (eisensteinToComplex_ne_zero t ht ps4GenMatE_det_ne_zero) ∈
        stabSetPGL (penroseXSet t ht) := by
      have hx' : (toStab g_ps4 : PGL(2, ℂ))⁻¹ = (x : PGL(2, ℂ))⁻¹ := congrArg Inv.inv hx.symm
      rw [hps4_val, inv_inv] at hx'
      exact hx' ▸ inv_mem x.2
    obtain ⟨j, hj⟩ := (mem_penroseXSet_iff t ht _).mp
      ((mem_stabSetPGL_iff.mp hX (penroseXPt t ht 2)).mpr
        ((mem_penroseXSet_iff t ht _).mpr ⟨2, rfl⟩))
    rw [penroseXPt_apply, penroseXPt_apply] at hj
    have h_amb : eisensteinToComplex t ht (penroseXE 2).1 ≠ 0 ∨
        eisensteinToComplex t ht (penroseXE 2).2 ≠ 0 :=
      (penroseXE_ne_zero 2).elim (fun h ↦ Or.inl (eisensteinToComplex_ne_zero t ht h))
        (fun h ↦ Or.inr (eisensteinToComplex_ne_zero t ht h))
    rw [RingHom.mapPGL_smul_ptOfVec _ ps4GenMatE _ _ _ h_amb,
      ptOfVec_eq_iff (eisensteinToComplex t ht) (eisensteinToComplex_injective t ht)
        (penroseXE_ne_zero j)
        (mat2_mul_vec_ne_zero ps4GenMatE ps4GenMatE_det_ne_zero (penroseXE_ne_zero 2))] at hj
    exact ps4GenMatE_two_not_X j hj.symm
  have hlt : alternatingGroup (Fin 4) < φ.range :=
    lt_of_le_of_ne (hH₀_alt ▸ hH₀_le) fun heq ↦ hps4_not_alt (heq ▸ ⟨g_ps4, rfl⟩)
  exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, MonoidHom.range_eq_top.mp
    (subgroup_perm_fin_four_eq_top_of_alternating_lt hlt)⟩⟩

private lemma penrose_distinct_arrow (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (a b c : Fin 10) (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide)
    (hac : a ≠ c := by decide) :
    lineProjHom (penroseLines_pairwise_skew t ht a b hab)
        (penroseLines_pairwise_skew t ht b c hbc) ∈
      (lineConfigDistinctSubgroupoid (penroseLineSet t ht)).arrows
        (penroseLine t ht a) (penroseLine t ht c) :=
  lineProjHom_mem_lineConfigDistinctSubgroupoid
    ((mem_penroseLineSet_iff t ht _).mpr ⟨a, rfl⟩)
    ((mem_penroseLineSet_iff t ht _).mpr ⟨b, rfl⟩)
    ((mem_penroseLineSet_iff t ht _).mpr ⟨c, rfl⟩)
    (penroseLines_pairwise_skew t ht a b hab) (penroseLines_pairwise_skew t ht b c hbc)
    ((penroseLines_injective t ht).ne hac)

/-- **Theorem `PS4`** (distinct-triple groupoid $(\mathcal{L}, \Pi^*)$, Section 4.2): the
restricted configuration groupoid of all 10 Penrose spread lines has group isomorphic to $S_4$. -/
theorem ps4_distinct (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    HasGroupOfGroupoid ↑(lineConfigDistinctSubgroupoid (penroseLineSet t ht)).objs
      (Equiv.Perm (Fin 4)) := by
  have h₀ : penroseLine t ht 0 ∈ (lineConfigDistinctSubgroupoid (penroseLineSet t ht)).objs :=
    (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr
      ((mem_penroseLineSet_iff t ht _).mpr ⟨0, rfl⟩)
  let S := lineConfigDistinctSubgroupoid (penroseLineSet t ht)
  let h024 := penrose_distinct_arrow t ht 0 2 4
  let h460 := penrose_distinct_arrow t ht 4 6 0
  let h480 := penrose_distinct_arrow t ht 4 8 0
  let h012 := penrose_distinct_arrow t ht 0 1 2
  let h240 := penrose_distinct_arrow t ht 2 4 0
  obtain ⟨e⟩ := ps4_vertexGroup_iso_S4_of_le t ht
    (lineConfigDistinctSubgroupoid_le (penroseLineSet t ht)) h₀
    (S.mul h024 h460) (S.mul h024 (S.mul h480 (S.mul h024 h460))) (S.mul h012 h240)
  exact hasGroupOfGroupoid_of_isConnectedGroupoid (penroseDistinctGroupoid_connected t ht)
    ⟨penroseLine t ht 0, h₀⟩ e

/-- **Proposition** (Section 4.2): the full Penrose configuration groupoid $(\mathcal{L}, \Pi)$ has
group isomorphic to $S_4$. -/
theorem ps4_prop (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    HasGroupOfGroupoid ↑(lineConfigSubgroupoid (penroseLineSet t ht)).objs
      (Equiv.Perm (Fin 4)) := by
  have h₀ : penroseLine t ht 0 ∈ (lineConfigSubgroupoid (penroseLineSet t ht)).objs :=
    (mem_lineConfigSubgroupoid_objs_iff _ _).mpr
      ((mem_penroseLineSet_iff t ht _).mpr ⟨0, rfl⟩)
  let S := lineConfigSubgroupoid (penroseLineSet t ht)
  let lift {L₁ L₃ : ProjLine ℂ} {f : L₁ ⟶ L₃}
      (hf : f ∈ (lineConfigDistinctSubgroupoid (penroseLineSet t ht)).arrows L₁ L₃) :
      f ∈ S.arrows L₁ L₃ :=
    (Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le (penroseLineSet t ht)) hf
  let h024 := lift (penrose_distinct_arrow t ht 0 2 4)
  let h460 := lift (penrose_distinct_arrow t ht 4 6 0)
  let h480 := lift (penrose_distinct_arrow t ht 4 8 0)
  let h012 := lift (penrose_distinct_arrow t ht 0 1 2)
  let h240 := lift (penrose_distinct_arrow t ht 2 4 0)
  obtain ⟨e⟩ := ps4_vertexGroup_iso_S4_of_le t ht le_rfl h₀
    (S.mul h024 h460) (S.mul h024 (S.mul h480 (S.mul h024 h460))) (S.mul h012 h240)
  exact hasGroupOfGroupoid_of_isConnectedGroupoid (penroseGroupoid_connected t ht)
    ⟨penroseLine t ht 0, h₀⟩ e

end TheoremPS4

end Papers.arxiv_2511_05454
