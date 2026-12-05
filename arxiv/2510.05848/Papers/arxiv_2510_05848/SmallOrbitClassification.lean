module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Papers.arxiv_2510_05848.OrbitCounting

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Orbit and Isomorphism-Class Classification for Small Parameters (Table `tab:class`)

This module proves the exact nondegenerate orbit counts `nondegOrbitCount m d`, primitive
isomorphism-class counts `Nat.card (Quotient (primitiveAlgIsoSetoid m d))`, and total
isomorphism-class counts `Nat.card (Quotient (algIsoSetoid m d))` for all rows of Table
`\label{tab:class}` in Civino–Fedele (`arXiv:2510.05848` v1) with $m \in \{2, 3\}$, $(m = 4,
1 \le d \le 4)$, $(m = 5, 1 \le d \le 2)$, and $(m = 6, d = 1)$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

/-! ### 1. Shared Orbit-Counting Helpers and $\mathrm{GL}(m, \mathbb{F}_2)$ Cardinalities -/

section Helpers
private lemma card_gl_four : Nat.card (GL (Fin 4) (ZMod 2)) = 20160 := by
  rw [Matrix.card_GL_field]; decide
private lemma card_gl_five : Nat.card (GL (Fin 5) (ZMod 2)) = 9999360 := by
  rw [Matrix.card_GL_field]; decide
private lemma nondegOrbitCount_eq_zero_of_count_eq_zero {m k : ℕ}
    (h : nondegAltSubspaceCount m k = 0) : nondegOrbitCount m k = 0 := by
  classical
  rw [nondegAltSubspaceCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at h
  have : IsEmpty (Quotient (nondegSubspaceSetoid m k)) := ⟨fun q ↦ Quotient.inductionOn q h.false⟩
  rw [nondegOrbitCount_def]; exact Nat.card_of_isEmpty
private lemma nondegOrbitCount_eq_zero_of_finrank_lt {m d : ℕ} (hd : m.choose 2 < d) :
    nondegOrbitCount m d = 0 := by
  have : IsEmpty {ℬ : Submodule (ZMod 2) (AltMatrixF2 m) //
      Module.finrank (ZMod 2) ℬ = d ∧ IsNondegenerateAltSubspace ℬ} := ⟨fun ⟨ℬ, hℬ, _⟩ ↦ by
    have hle := Submodule.finrank_le ℬ; rw [finrank_altMatrixF2, hℬ] at hle; omega⟩
  have : IsEmpty (Quotient (nondegSubspaceSetoid m d)) :=
    ⟨fun q ↦ Quotient.inductionOn q isEmptyElim⟩
  rw [nondegOrbitCount_def]; exact Nat.card_of_isEmpty
private lemma nondegOrbitCount_one_of_pos {m : ℕ} (hpos : 0 < nondegAltSubspaceCount m 1) :
    nondegOrbitCount m 1 = 1 := by
  classical
  rw [nondegAltSubspaceCount_def, Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hpos
  have : Nonempty (Quotient (nondegSubspaceSetoid m 1)) := ⟨Quotient.mk _ hpos.some⟩
  have : Subsingleton (Quotient (nondegSubspaceSetoid m 1)) := ⟨fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun ⟨ℬ₁, h1, hnd1⟩ ⟨ℬ₂, h2, hnd2⟩ ↦ Quotient.sound <| by
      let b₁ : Fin 1 → AltMatrixF2 m := fun _ ↦ (Module.finBasisOfFinrankEq (ZMod 2) ℬ₁ h1 0).1
      let b₂ : Fin 1 → AltMatrixF2 m := fun _ ↦ (Module.finBasisOfFinrankEq (ZMod 2) ℬ₂ h2 0).1
      have hsp (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) (hℬ : Module.finrank (ZMod 2) ℬ = 1) :
          Submodule.span (ZMod 2) (Set.range fun _ : Fin 1 ↦
            (Module.finBasisOfFinrankEq (ZMod 2) ℬ hℬ 0).1) = ℬ := by
        let bas := Module.finBasisOfFinrankEq (ZMod 2) ℬ hℬ
        have hrng : (Set.range fun _ : Fin 1 ↦ (bas 0).1) = Set.range (ℬ.subtype ∘ bas) := by
          ext x; simp only [Set.mem_range, Function.comp_apply, Submodule.coe_subtype]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨0, h⟩, fun ⟨i, h⟩ ↦ ⟨0, (Fin.eq_zero i) ▸ h⟩⟩
        rw [hrng, Set.range_comp, ← LinearMap.map_span, bas.span_eq, Submodule.map_top,
          Submodule.range_subtype]
      have hr₁ := (isNondegenerateAltSubspace_span_range_iff b₁).mp ((hsp ℬ₁ h1).symm ▸ hnd1)
      have hr₂ := (isNondegenerateAltSubspace_span_range_iff b₂).mp ((hsp ℬ₂ h2).symm ▸ hnd2)
      have hc := (nonempty_ringEquiv_iff_areCongruentAltSubspaces hr₁ hr₂).mp
        (nonempty_ringEquiv_of_finrank_one hr₁ hr₂ ((hsp ℬ₁ h1).symm ▸ h1) ((hsp ℬ₂ h2).symm ▸ h2))
      rwa [hsp ℬ₁ h1, hsp ℬ₂ h2] at hc⟩
  rw [nondegOrbitCount_def]; exact Nat.card_unique
private lemma linearIndependent_of_linComb_ne_zero {m k : ℕ} (B : Fin k → AltMatrixF2 m)
    (h : (List.range (2 ^ k)).tail.all
      (fun c ↦ linCombRowsBits m (toSeqRows B) c != List.replicate m 0) = true) :
    LinearIndependent (ZMod 2) B := by
  rw [Fintype.linearIndependent_iff]; intro g hg; by_contra hne; push Not at hne
  have hgn0 : g ≠ 0 := fun h0 ↦ let ⟨i, hi⟩ := hne; hi (congrFun h0 i)
  have hchk := List.all_eq_true.mp h (vecBits g)
    (mem_tail_range_iff.mpr ⟨Nat.pos_of_ne_zero ((vecBits_ne_zero_iff g).mpr hgn0), vecBits_lt g⟩)
  rw [linCombRowsBits_matRowsBits, show (∑ r : Fin k, g r • (B r).1) = 0 from by
    simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hg] at hchk
  have h0 : matRowsBits (0 : Matrix (Fin m) (Fin m) (ZMod 2)) = List.replicate m 0 := by
    rw [matRowsBits_eq_map]; exact List.ext_getElem (by simp) fun i _ _ ↦ by
      simp only [List.getElem_map, List.getElem_replicate]; exact vecBits_zero
  rw [h0] at hchk; simp at hchk
private lemma isNondegenerate_span_of_bits {m k : ℕ} (hm : m ≤ 6) (B : Fin k → AltMatrixF2 m)
    (h : isNondegenerateBits m (toSeqRows B) = true) :
    IsNondegenerateAltSubspace (Submodule.span (ZMod 2) (Set.range B)) :=
  (isNondegenerateAltSubspace_span_range_iff B).mpr (isNondegenerate_of_radCountBits hm B h)
private lemma natCard_selfCongr_le_of_bound {m k s : ℕ} (hm : m ≤ 6)
    {B : Fin k → AltMatrixF2 m} (hli : LinearIndependent (ZMod 2) B)
    (hb : countSCBound m k (toSeqRows B) ≤ s) :
    Nat.card (selfCongruenceGroup (Submodule.span (ZMod 2) (Set.range B))) ≤ s :=
  (natCard_selfCongruenceGroup_le_countSCBound hm hli).trans hb
end Helpers

/-! ### 2. Classification for $m = 2$ and $m = 3$ -/

section SmallAmbientM2M3

/-- For $m = 2, d = 1$, `nondegOrbitCount 2 1 = 1`. -/
theorem nondegOrbitCount_two_one : nondegOrbitCount 2 1 = 1 := nondegOrbitCount_one_of_pos (by
  rw [← sCount_one_right_eq_nondegAltSubspaceCount (by decide : 0 < 2), sCount_two_one]; decide)

/-- For $m = 2$ and $d \ge 2$, `nondegOrbitCount 2 d = 0`. -/
theorem nondegOrbitCount_two_of_two_le {d : ℕ} (hd : 2 ≤ d) : nondegOrbitCount 2 d = 0 :=
  nondegOrbitCount_eq_zero_of_finrank_lt (by rw [show Nat.choose 2 2 = 1 from rfl]; omega)

/-- For $m = 2, d \ge 1$, `Nat.card (Quotient (algIsoSetoid 2 d)) = 1`. -/
theorem natCard_algIso_two {d : ℕ} (hd : 1 ≤ d) : Nat.card (Quotient (algIsoSetoid 2 d)) = 1 := by
  have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 d :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  rw [natCard_algIso_eq_sum_nondegOrbitCount 2 d (by decide),
    ← Finset.sum_subset hsub fun k hk hne ↦
      nondegOrbitCount_two_of_two_le (by have := (Finset.mem_Icc.mp hk).1
                                         have : k ≠ 1 := fun h ↦ hne (Finset.mem_singleton.mpr h)
                                         omega), Finset.sum_singleton, nondegOrbitCount_two_one]

/-- For $m = 2, d = 1$, `Nat.card (Quotient (primitiveAlgIsoSetoid 2 1)) = 1`. -/
theorem natCard_primitiveAlgIso_two_one :
    Nat.card (Quotient (primitiveAlgIsoSetoid 2 1)) = 1 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_two_one]

/-- For $m = 2$ and $d \ge 2$, `Nat.card (Quotient (primitiveAlgIsoSetoid 2 d)) = 0`. -/
theorem natCard_primitiveAlgIso_two_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    Nat.card (Quotient (primitiveAlgIsoSetoid 2 d)) = 0 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_two_of_two_le hd]

/-- For $m = 3, d = 1$, `nondegOrbitCount 3 1 = 0`. -/
theorem nondegOrbitCount_three_one : nondegOrbitCount 3 1 = 0 :=
  nondegOrbitCount_eq_zero_of_count_eq_zero nondegAltSubspaceCount_three_one

/-- For $m = 3, d = 2$, `nondegOrbitCount 3 2 = 1`. -/
theorem nondegOrbitCount_three_two : nondegOrbitCount 3 2 = 1 := by
  have hli := linearIndependent_of_linComb_ne_zero stdThreeTwo (by decide)
  have : Nonempty (Quotient (nondegSubspaceSetoid 3 2)) :=
    ⟨Quotient.mk _ ⟨Submodule.span (ZMod 2) (Set.range stdThreeTwo),
      by rw [finrank_span_eq_card hli, Fintype.card_fin],
      (isNondegenerateAltSubspace_span_range_iff stdThreeTwo).mpr
        stdThreeTwo_nondegenerate_and_isPrimitive.1⟩⟩
  have : Subsingleton (Quotient (nondegSubspaceSetoid 3 2)) := ⟨fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun ⟨_, h1, _⟩ ⟨_, h2, _⟩ ↦ Quotient.sound
      (areCongruentAltSubspaces_trans (areCongruentAltSubspaces_dim_three_of_finrank_two h1)
        (areCongruentAltSubspaces_symm (areCongruentAltSubspaces_dim_three_of_finrank_two h2)))⟩
  rw [nondegOrbitCount_def]; exact Nat.card_unique

/-- For $m = 3, d = 3$, `nondegOrbitCount 3 3 = 1` ($\Lambda_3$ itself). -/
theorem nondegOrbitCount_three_three : nondegOrbitCount 3 3 = 1 := by
  have hli := linearIndependent_of_linComb_ne_zero stdThreeThree (by decide)
  have : Nonempty (Quotient (nondegSubspaceSetoid 3 3)) :=
    ⟨Quotient.mk _ ⟨Submodule.span (ZMod 2) (Set.range stdThreeThree),
      by rw [finrank_span_eq_card hli, Fintype.card_fin],
      (isNondegenerateAltSubspace_span_range_iff stdThreeThree).mpr
        stdThreeThree_nondegenerate_and_isPrimitive.1⟩⟩
  have : Subsingleton (Quotient (nondegSubspaceSetoid 3 3)) := ⟨fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun ⟨ℬ₁, h1, _⟩ ⟨ℬ₂, h2, _⟩ ↦ by
      have ht1 : ℬ₁ = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h1, finrank_altMatrixF2]; rfl)
      have ht2 : ℬ₂ = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h2, finrank_altMatrixF2]; rfl)
      rw [Quotient.eq]; change AreCongruentAltSubspaces ℬ₁ ℬ₂
      rw [ht1, ht2]; exact areCongruentAltSubspaces_refl ⊤⟩
  rw [nondegOrbitCount_def]; exact Nat.card_unique

/-- For $m = 3$ and $d \ge 4$, `nondegOrbitCount 3 d = 0`. -/
theorem nondegOrbitCount_three_of_four_le {d : ℕ} (hd : 4 ≤ d) : nondegOrbitCount 3 d = 0 :=
  nondegOrbitCount_eq_zero_of_finrank_lt (by rw [show Nat.choose 3 2 = 3 from rfl]; omega)

/-- For $m = 3, d = 1$, `Nat.card (Quotient (primitiveAlgIsoSetoid 3 1)) = 0`. -/
theorem natCard_primitiveAlgIso_three_one :
    Nat.card (Quotient (primitiveAlgIsoSetoid 3 1)) = 0 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_three_one]

/-- For $m = 3, d = 2$, `Nat.card (Quotient (primitiveAlgIsoSetoid 3 2)) = 1`. -/
theorem natCard_primitiveAlgIso_three_two :
    Nat.card (Quotient (primitiveAlgIsoSetoid 3 2)) = 1 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_three_two]

/-- For $m = 3, d = 3$, `Nat.card (Quotient (primitiveAlgIsoSetoid 3 3)) = 1`. -/
theorem natCard_primitiveAlgIso_three_three :
    Nat.card (Quotient (primitiveAlgIsoSetoid 3 3)) = 1 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_three_three]

/-- For $m = 3$ and $d \ge 4$, `Nat.card (Quotient (primitiveAlgIsoSetoid 3 d)) = 0`. -/
theorem natCard_primitiveAlgIso_three_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    Nat.card (Quotient (primitiveAlgIsoSetoid 3 d)) = 0 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_three_of_four_le hd]

/-- For $m = 3, d = 2$, `Nat.card (Quotient (algIsoSetoid 3 2)) = 1`. -/
theorem natCard_algIso_three_two : Nat.card (Quotient (algIsoSetoid 3 2)) = 1 := by
  rw [natCard_algIso_eq_sum_nondegOrbitCount 3 2 (by decide),
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, nondegOrbitCount_three_one, nondegOrbitCount_three_two]

/-- For $m = 3, d \ge 3$, `Nat.card (Quotient (algIsoSetoid 3 d)) = 2`. -/
theorem natCard_algIso_three_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    Nat.card (Quotient (algIsoSetoid 3 d)) = 2 := by
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 d := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]; rcases hk with rfl | rfl | rfl <;> omega
  rw [natCard_algIso_eq_sum_nondegOrbitCount 3 d (by decide), ← Finset.sum_subset hsub
    fun k hk hne ↦ nondegOrbitCount_three_of_four_le (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      have := (Finset.mem_Icc.mp hk).1; omega), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, nondegOrbitCount_three_one,
    nondegOrbitCount_three_two, nondegOrbitCount_three_three]; norm_num
end SmallAmbientM2M3

/-! ### 3. Classification for $m = 4, d \in \{1, 2, 3\}$ -/

section AmbientFourSmallD
private def E4 (i j : Fin 4) : AltMatrixF2 4 := stdAltBasisF2 i j
private def rep41 : Fin 1 → AltMatrixF2 4 := ![E4 0 1 + E4 2 3]
private def rep42a : Fin 2 → AltMatrixF2 4 := ![E4 0 1 + E4 0 2 + E4 1 3, E4 0 3 + E4 1 2 + E4 1 3]
private def rep42b : Fin 2 → AltMatrixF2 4 := ![E4 0 3 + E4 1 2, E4 1 3]
private def rep42c : Fin 2 → AltMatrixF2 4 := ![E4 0 1, E4 2 3]
private def rep43a : Fin 3 → AltMatrixF2 4 := ![E4 0 1, E4 0 3, E4 0 2]
private def rep43b : Fin 3 → AltMatrixF2 4 := ![E4 1 2, E4 0 1 + E4 0 2 + E4 2 3, E4 0 2 + E4 1 3]
private def rep43c : Fin 3 → AltMatrixF2 4 := ![E4 2 3, E4 0 3 + E4 1 2, E4 1 3]
private def rep43d : Fin 3 → AltMatrixF2 4 := ![E4 0 2 + E4 0 3, E4 0 3 + E4 1 2, E4 1 3]
private def rep43e : Fin 3 → AltMatrixF2 4 := ![E4 2 3, E4 1 2 + E4 2 3, E4 0 1]

/-- For $m = 4, d = 1$, `nondegOrbitCount 4 1 = 1` (size $28$, stabilizer $720$). -/
theorem nondegOrbitCount_four_one : nondegOrbitCount 4 1 = 1 := by
  have hli := linearIndependent_of_linComb_ne_zero rep41 (by decide)
  exact (complete_orbit_partition_of_sum_eq (m := 4) (k := 1) (r := 1)
    (fun _ ↦ Submodule.span (ZMod 2) (Set.range rep41))
    (fun _ ↦ by rw [finrank_span_eq_card hli, Fintype.card_fin])
    (fun _ ↦ isNondegenerate_span_of_bits (by decide) rep41 (by decide))
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij) (fun _ ↦ 720)
    (fun _ ↦ natCard_selfCongr_le_of_bound (by decide) hli (by decide +kernel))
    (fun _ ↦ by rw [card_gl_four]; exact ⟨28, rfl⟩)
    (by rw [Fin.sum_univ_one, card_gl_four, nondegAltSubspaceCount_four_one])).2.2

/-- For $m = 4, d = 1$, `Nat.card (Quotient (primitiveAlgIsoSetoid 4 1)) = 1`. -/
theorem natCard_primitiveAlgIso_four_one :
    Nat.card (Quotient (primitiveAlgIsoSetoid 4 1)) = 1 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_four_one]

/-- For $m = 4, d = 1$, `Nat.card (Quotient (algIsoSetoid 4 1)) = 1`. -/
theorem natCard_algIso_four_one : Nat.card (Quotient (algIsoSetoid 4 1)) = 1 := by
  rw [natCard_algIso_eq_sum_nondegOrbitCount 4 1 (by decide),
    show Finset.Icc 1 1 = {1} from by decide, Finset.sum_singleton, nondegOrbitCount_four_one]

private lemma li_rep42a : LinearIndependent (ZMod 2) rep42a :=
  linearIndependent_of_linComb_ne_zero rep42a (by decide)
private lemma li_rep42b : LinearIndependent (ZMod 2) rep42b :=
  linearIndependent_of_linComb_ne_zero rep42b (by decide)
private lemma li_rep42c : LinearIndependent (ZMod 2) rep42c :=
  linearIndependent_of_linComb_ne_zero rep42c (by decide)
private lemma nc_42ab : ¬ AreCongruentAltSubspaces (Submodule.span (ZMod 2) (Set.range rep42a))
    (Submodule.span (ZMod 2) (Set.range rep42b)) :=
  not_areCongruentAltSubspaces_of_notCongrCheck (by decide) li_rep42a li_rep42b (by decide +kernel)
private lemma nc_42ac : ¬ AreCongruentAltSubspaces (Submodule.span (ZMod 2) (Set.range rep42a))
    (Submodule.span (ZMod 2) (Set.range rep42c)) :=
  not_areCongruentAltSubspaces_of_notCongrCheck (by decide) li_rep42a li_rep42c (by decide +kernel)
private lemma nc_42bc : ¬ AreCongruentAltSubspaces (Submodule.span (ZMod 2) (Set.range rep42b))
    (Submodule.span (ZMod 2) (Set.range rep42c)) :=
  not_areCongruentAltSubspaces_of_notCongrCheck (by decide) li_rep42b li_rep42c (by decide +kernel)

/-- For $m = 4, d = 2$, `nondegOrbitCount 4 2 = 3` (sizes $56, 210, 280$). -/
theorem nondegOrbitCount_four_two : nondegOrbitCount 4 2 = 3 := by
  have hscA := natCard_selfCongr_le_of_bound (by decide) li_rep42a (by decide +kernel : _ ≤ 360)
  have hscB := natCard_selfCongr_le_of_bound (by decide) li_rep42b (by decide +kernel : _ ≤ 96)
  have hscC := natCard_selfCongr_le_of_bound (by decide) li_rep42c (by decide +kernel : _ ≤ 72)
  have hndA := isNondegenerate_span_of_bits (by decide) rep42a (by decide)
  have hndB := isNondegenerate_span_of_bits (by decide) rep42b (by decide)
  have hndC := isNondegenerate_span_of_bits (by decide) rep42c (by decide)
  let seqs : Fin 3 → (Fin 2 → AltMatrixF2 4) := ![rep42a, rep42b, rep42c]
  have hli : ∀ i : Fin 3, LinearIndependent (ZMod 2) (seqs i) := fun i ↦ by
    fin_cases i; exacts [li_rep42a, li_rep42b, li_rep42c]
  exact (complete_orbit_partition_of_sum_eq (m := 4) (k := 2) (r := 3)
    (fun i ↦ Submodule.span (ZMod 2) (Set.range (seqs i)))
    (fun i ↦ by rw [finrank_span_eq_card (hli i), Fintype.card_fin])
    (fun i ↦ by fin_cases i; exacts [hndA, hndB, hndC])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact nc_42ab | exact nc_42ac | exact nc_42bc
      | exact fun h ↦ nc_42ab (areCongruentAltSubspaces_symm h)
      | exact fun h ↦ nc_42ac (areCongruentAltSubspaces_symm h)
      | exact fun h ↦ nc_42bc (areCongruentAltSubspaces_symm h))
    ![360, 96, 72] (fun i ↦ by fin_cases i; exacts [hscA, hscB, hscC])
    (fun i ↦ by fin_cases i <;> rw [card_gl_four] <;>
      [exact ⟨56, rfl⟩; exact ⟨210, rfl⟩; exact ⟨280, rfl⟩])
    (by rw [Fin.sum_univ_three, card_gl_four, nondegAltSubspaceCount_four_two]; norm_num)).2.2

/-- For $m = 4, d = 2$, `Nat.card (Quotient (primitiveAlgIsoSetoid 4 2)) = 3`. -/
theorem natCard_primitiveAlgIso_four_two :
    Nat.card (Quotient (primitiveAlgIsoSetoid 4 2)) = 3 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_four_two]

/-- For $m = 4, d = 2$, `Nat.card (Quotient (algIsoSetoid 4 2)) = 4`. -/
theorem natCard_algIso_four_two : Nat.card (Quotient (algIsoSetoid 4 2)) = 4 := by
  rw [natCard_algIso_eq_sum_nondegOrbitCount 4 2 (by decide),
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, nondegOrbitCount_four_one, nondegOrbitCount_four_two]

private lemma li_rep43a : LinearIndependent (ZMod 2) rep43a :=
  linearIndependent_of_linComb_ne_zero rep43a (by decide)
private lemma li_rep43b : LinearIndependent (ZMod 2) rep43b :=
  linearIndependent_of_linComb_ne_zero rep43b (by decide)
private lemma li_rep43c : LinearIndependent (ZMod 2) rep43c :=
  linearIndependent_of_linComb_ne_zero rep43c (by decide)
private lemma li_rep43d : LinearIndependent (ZMod 2) rep43d :=
  linearIndependent_of_linComb_ne_zero rep43d (by decide)
private lemma li_rep43e : LinearIndependent (ZMod 2) rep43e :=
  linearIndependent_of_linComb_ne_zero rep43e (by decide)
private def seq43 : Fin 5 → (Fin 3 → AltMatrixF2 4)
  | 0 => rep43a | 1 => rep43b | 2 => rep43c | 3 => rep43d | 4 => rep43e
private lemma nc43 {B C : Fin 3 → AltMatrixF2 4} (hB : LinearIndependent (ZMod 2) B)
    (hC : LinearIndependent (ZMod 2) C)
    (hk : notCongrCheck 4 3 (toSeqRows B) (toSeqRows C) = true) :
    ¬ AreCongruentAltSubspaces (Submodule.span (ZMod 2) (Set.range B))
      (Submodule.span (ZMod 2) (Set.range C)) :=
  not_areCongruentAltSubspaces_of_notCongrCheck (by decide) hB hC hk
private lemma noncongr_rep43 {i j : Fin 5} (hij : i ≠ j) :
    ¬ AreCongruentAltSubspaces (Submodule.span (ZMod 2) (Set.range (seq43 i)))
      (Submodule.span (ZMod 2) (Set.range (seq43 j))) := by
  suffices hlt : ∀ a b : Fin 5, a < b → ¬ AreCongruentAltSubspaces
      (Submodule.span (ZMod 2) (Set.range (seq43 a)))
      (Submodule.span (ZMod 2) (Set.range (seq43 b))) by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact fun hc ↦ hlt j i h (areCongruentAltSubspaces_symm hc)
  intro a b hab; match a, b with
  | 0, 1 => exact nc43 li_rep43a li_rep43b (by decide +kernel)
  | 0, 2 => exact nc43 li_rep43a li_rep43c (by decide +kernel)
  | 0, 3 => exact nc43 li_rep43a li_rep43d (by decide +kernel)
  | 0, 4 => exact nc43 li_rep43a li_rep43e (by decide +kernel)
  | 1, 2 => exact nc43 li_rep43b li_rep43c (by decide +kernel)
  | 1, 3 => exact nc43 li_rep43b li_rep43d (by decide +kernel)
  | 1, 4 => exact nc43 li_rep43b li_rep43e (by decide +kernel)
  | 2, 3 => exact nc43 li_rep43c li_rep43d (by decide +kernel)
  | 2, 4 => exact nc43 li_rep43c li_rep43e (by decide +kernel)
  | 3, 4 => exact nc43 li_rep43d li_rep43e (by decide +kernel)
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 4, 0 | 4, 1 | 4, 2
  | 4, 3 | 4, 4 => exact absurd hab (by decide)

/-- For $m = 4, d = 3$, `nondegOrbitCount 4 3 = 5` (sizes $15, 70, 105, 560, 630$). -/
theorem nondegOrbitCount_four_three : nondegOrbitCount 4 3 = 5 := by
  have hscA := natCard_selfCongr_le_of_bound (by decide) li_rep43a (by decide +kernel : _ ≤ 1344)
  have hscB := natCard_selfCongr_le_of_bound (by decide) li_rep43b (by decide +kernel : _ ≤ 288)
  have hscC := natCard_selfCongr_le_of_bound (by decide) li_rep43c (by decide +kernel : _ ≤ 192)
  have hscD := natCard_selfCongr_le_of_bound (by decide) li_rep43d (by decide +kernel : _ ≤ 36)
  have hscE := natCard_selfCongr_le_of_bound (by decide) li_rep43e (by decide +kernel : _ ≤ 32)
  have hndA := isNondegenerate_span_of_bits (by decide) rep43a (by decide)
  have hndB := isNondegenerate_span_of_bits (by decide) rep43b (by decide)
  have hndC := isNondegenerate_span_of_bits (by decide) rep43c (by decide)
  have hndD := isNondegenerate_span_of_bits (by decide) rep43d (by decide)
  have hndE := isNondegenerate_span_of_bits (by decide) rep43e (by decide)
  have hli : ∀ i : Fin 5, LinearIndependent (ZMod 2) (seq43 i) := fun i ↦ by
    fin_cases i; exacts [li_rep43a, li_rep43b, li_rep43c, li_rep43d, li_rep43e]
  exact (complete_orbit_partition_of_sum_eq (m := 4) (k := 3) (r := 5)
    (fun i ↦ Submodule.span (ZMod 2) (Set.range (seq43 i)))
    (fun i ↦ by rw [finrank_span_eq_card (hli i), Fintype.card_fin])
    (fun i ↦ by fin_cases i; exacts [hndA, hndB, hndC, hndD, hndE])
    (fun _ _ hij ↦ noncongr_rep43 hij) ![1344, 288, 192, 36, 32]
    (fun i ↦ by fin_cases i; exacts [hscA, hscB, hscC, hscD, hscE])
    (fun i ↦ by fin_cases i <;> rw [card_gl_four] <;>
      [exact ⟨15, rfl⟩; exact ⟨70, rfl⟩; exact ⟨105, rfl⟩; exact ⟨560, rfl⟩; exact ⟨630, rfl⟩])
    (by rw [Fin.sum_univ_five, card_gl_four, nondegAltSubspaceCount_four_three]; norm_num)).2.2

/-- For $m = 4, d = 3$, `Nat.card (Quotient (primitiveAlgIsoSetoid 4 3)) = 5`. -/
theorem natCard_primitiveAlgIso_four_three :
    Nat.card (Quotient (primitiveAlgIsoSetoid 4 3)) = 5 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_four_three]

/-- For $m = 4, d = 3$, `Nat.card (Quotient (algIsoSetoid 4 3)) = 9`. -/
theorem natCard_algIso_four_three : Nat.card (Quotient (algIsoSetoid 4 3)) = 9 := by
  rw [natCard_algIso_eq_sum_nondegOrbitCount 4 3 (by decide),
    show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, nondegOrbitCount_four_one,
    nondegOrbitCount_four_two, nondegOrbitCount_four_three]; norm_num
end AmbientFourSmallD

/-! ### 4. Classification for $m = 4, d = 4$ via Half-Trace Duality -/

section AmbientFourDimFour

/-- The half-trace bilinear pairing $\langle M, N \rangle = \sum_{i < j} M_{i,j} N_{i,j}$ on
$\Lambda_4 = \mathrm{AltMatrixF2}\ 4$. -/
def halfTraceBilin : LinearMap.BilinForm (ZMod 2) (AltMatrixF2 4) :=
  LinearMap.mk₂ (ZMod 2)
    (fun M N ↦ ∑ i : Fin 4, ∑ j : Fin 4, if i < j then M.1 i j * N.1 i j else 0)
    (fun _ _ _ ↦ by
      simp only [Submodule.coe_add, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
    (fun _ _ _ ↦ by
      simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
    (fun _ _ _ ↦ by
      simp only [Submodule.coe_add, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
    (fun _ _ _ ↦ by
      simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)

/-- The half-trace pairing `halfTraceBilin` on $\Lambda_4$ is symmetric. -/
theorem halfTraceBilin_symm (M N : AltMatrixF2 4) : halfTraceBilin M N = halfTraceBilin N M := by
  change (∑ i : Fin 4, ∑ j : Fin 4, if i < j then M.1 i j * N.1 i j else 0) =
    ∑ i : Fin 4, ∑ j : Fin 4, if i < j then N.1 i j * M.1 i j else 0
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma halfTraceBilin_sepLeft (M : AltMatrixF2 4)
    (hM : ∀ N : AltMatrixF2 4, halfTraceBilin M N = 0) : M = 0 := by
  apply Subtype.ext
  have hlt : ∀ i j : Fin 4, i < j → M.1 i j = 0 := fun i j hij ↦ by
    have h0 := hM (stdAltBasisF2 i j)
    change (∑ a : Fin 4, ∑ b : Fin 4, if a < b then M.1 a b * (stdAltBasisF2 i j).1 a b else 0) =
      0 at h0
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide) | simpa [Fin.sum_univ_four, coe_stdAltBasisF2] using h0
  ext a b; rcases lt_trichotomy a b with h | rfl | h
  · exact hlt a b h
  · exact coe_altMatrixF2_diag M a
  · rw [coe_altMatrixF2_symm M b a]; exact hlt b a h

/-- The half-trace pairing `halfTraceBilin` on $\Lambda_4$ is nondegenerate. -/
theorem nondegenerate_halfTraceBilin : halfTraceBilin.Nondegenerate :=
  ⟨halfTraceBilin_sepLeft, fun N hN ↦ halfTraceBilin_sepLeft N fun M ↦
    (halfTraceBilin_symm N M).trans (hN M)⟩

/-- Transpose involution on $\mathrm{GL}(m, \mathbb{F}_2)$. -/
def glTranspose {m : ℕ} (A : GL (Fin m) (ZMod 2)) : GL (Fin m) (ZMod 2) where
  val := A.valᵀ; inv := A⁻¹.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

private lemma sum_alt_mul_eq_sum_lt {m : ℕ} (X : AltMatrixF2 m) (f : Fin m → Fin m → ZMod 2) :
    (∑ a : Fin m, ∑ b : Fin m, X.1 a b * f a b) =
      ∑ a : Fin m, ∑ b : Fin m, if a < b then X.1 a b * (f a b + f b a) else 0 := by
  have hsplit (a b : Fin m) : X.1 a b * f a b =
      (if a < b then X.1 a b * f a b else 0) + (if b < a then X.1 b a * f a b else 0) := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp
    · rw [coe_altMatrixF2_symm X a b]; simp [h, not_lt_of_gt h]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hsplit _ _,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b ↦ if b < a then X.1 b a * f a b else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring

/-- Congruence action by $A$ is adjoint to congruence action by $A^{\mathsf{T}}$ under
`halfTraceBilin`. -/
theorem halfTraceBilin_altMatrixCongrEquiv
    (A : GL (Fin 4) (ZMod 2)) (M N : AltMatrixF2 4) :
    halfTraceBilin (altMatrixCongrEquiv A M) N =
      halfTraceBilin M (altMatrixCongrEquiv (glTranspose A) N) := by
  change (∑ i : Fin 4, ∑ j : Fin 4, if i < j then (A.val * M.1 * A.valᵀ) i j * N.1 i j else 0) =
    ∑ a : Fin 4, ∑ b : Fin 4, if a < b then M.1 a b * (A.valᵀ * N.1 * A.val) a b else 0
  have hexp (P Q : Matrix (Fin 4) (Fin 4) (ZMod 2)) (X : AltMatrixF2 4) (i j : Fin 4) :
      (P * X.1 * Q) i j = ∑ a : Fin 4, ∑ b : Fin 4, X.1 a b * (P i a * Q b j) := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hite (P : Prop) [Decidable P] (f : Fin 4 → ZMod 2) :
      (if P then ∑ x, f x else 0) = ∑ x, if P then f x else 0 := by split_ifs <;> simp
  let F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ZMod 2 := fun i j a b ↦
    if i < j ∧ a < b then N.1 i j * M.1 a b * (A.val i a * A.val j b + A.val i b * A.val j a)
    else 0
  have hL : (∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then (A.val * M.1 * A.valᵀ) i j * N.1 i j else 0) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F i j a b :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm, hexp A.val A.valᵀ M i j,
        sum_alt_mul_eq_sum_lt M (fun a b ↦ A.val i a * A.valᵀ b j), Finset.mul_sum, hite]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum, hite]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hij : i < j <;> by_cases hab : a < b <;> simp [F, hij, hab]; ring
  have hR : (∑ a : Fin 4, ∑ b : Fin 4,
      if a < b then M.1 a b * (A.valᵀ * N.1 * A.val) a b else 0) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, F i j a b :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [hexp A.valᵀ A.val N a b,
        sum_alt_mul_eq_sum_lt N (fun i j ↦ A.valᵀ a i * A.val j b), Finset.mul_sum, hite]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, hite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j <;> by_cases hab : a < b <;> simp [F, hij, hab]; ring
  rw [hL, hR]
  have hs1 (i : Fin 4) : (∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F i j a b) =
      ∑ a : Fin 4, ∑ j : Fin 4, ∑ b : Fin 4, F i j a b := Finset.sum_comm
  simp_rw [hs1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs2 (i : Fin 4) : (∑ j : Fin 4, ∑ b : Fin 4, F i j a b) =
      ∑ b : Fin 4, ∑ j : Fin 4, F i j a b := Finset.sum_comm
  simp_rw [hs2]; rw [Finset.sum_comm]

private lemma orthogonal_map_altMatrixCongrEquiv (A : GL (Fin 4) (ZMod 2))
    (ℬ : Submodule (ZMod 2) (AltMatrixF2 4)) :
    halfTraceBilin.orthogonal (ℬ.map (altMatrixCongrEquiv A).toLinearMap) =
      (halfTraceBilin.orthogonal ℬ).map (altMatrixCongrEquiv (glTranspose A)⁻¹).toLinearMap := by
  ext N; rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map]
  refine ⟨fun hN ↦ ⟨altMatrixCongrEquiv (glTranspose A) N, ?_,
      (altMatrixCongrEquiv (glTranspose A)).symm_apply_apply N⟩, ?_⟩
  · rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro M hM
    rw [← halfTraceBilin_altMatrixCongrEquiv]
    exact hN (altMatrixCongrEquiv A M) (Submodule.mem_map_of_mem hM)
  · rintro ⟨K, hK, rfl⟩ X hX; obtain ⟨M, hM, rfl⟩ := Submodule.mem_map.mp hX
    dsimp only [LinearEquiv.coe_coe]; rw [halfTraceBilin_altMatrixCongrEquiv]
    change halfTraceBilin M (altMatrixCongrEquiv (glTranspose A)
      (altMatrixCongrEquiv (glTranspose A)⁻¹ K)) = 0
    rw [← altMatrixCongrEquiv_symm, LinearEquiv.apply_symm_apply]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hK M hM

/-- Two subspaces of $\Lambda_4$ are congruent iff their half-trace orthogonals are congruent. -/
theorem areCongruentAltSubspaces_iff_orthogonal (ℬ₁ ℬ₂ : Submodule (ZMod 2) (AltMatrixF2 4)) :
    AreCongruentAltSubspaces ℬ₁ ℬ₂ ↔
      AreCongruentAltSubspaces (halfTraceBilin.orthogonal ℬ₁) (halfTraceBilin.orthogonal ℬ₂) := by
  have hrefl : halfTraceBilin.IsRefl := LinearMap.BilinForm.IsSymm.isRefl ⟨halfTraceBilin_symm⟩
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨(glTranspose A)⁻¹, ?_⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  · rw [← hA, orthogonal_map_altMatrixCongrEquiv]
  · have h := orthogonal_map_altMatrixCongrEquiv B (halfTraceBilin.orthogonal ℬ₂)
    rw [hB, LinearMap.BilinForm.orthogonal_orthogonal nondegenerate_halfTraceBilin hrefl ℬ₁,
      LinearMap.BilinForm.orthogonal_orthogonal nondegenerate_halfTraceBilin hrefl ℬ₂] at h
    exact ⟨(glTranspose B)⁻¹, h.symm⟩

private lemma card_finrank_altMatrixF2_four {k : ℕ} (hk : k ≤ 6) :
    Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 4) // Module.finrank (ZMod 2) ℬ = k} =
      tCount (6 - k) k := by
  rw [Submodule.natCard_finrank_eq, Nat.card_zmod, finrank_altMatrixF2,
    show Nat.choose 4 2 = 6 from rfl, ← Nat.sub_add_cancel hk, ← tCount_eq_qBinom,
    Nat.add_sub_cancel]
private lemma isNondegenerateAltSubspace_of_finrank_four
    {ℬ : Submodule (ZMod 2) (AltMatrixF2 4)} (hℬ : Module.finrank (ZMod 2) ℬ = 4) :
    IsNondegenerateAltSubspace ℬ := by
  classical
  let s := Finset.univ.filter fun 𝒞 : Submodule (ZMod 2) (AltMatrixF2 4) ↦
    Module.finrank (ZMod 2) 𝒞 = 4
  have hs_card : s.card = 651 := by
    rw [← Nat.subtype_card s fun 𝒞 ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)),
      card_finrank_altMatrixF2_four (k := 4) (by decide), show 6 - 4 = 2 from rfl, tCount_two_four]
  have hs_nd : (s.filter IsNondegenerateAltSubspace).card = 651 := by
    rw [← nondegAltSubspaceCount_four_four, nondegAltSubspaceCount_def, Nat.card_eq_fintype_card,
      Fintype.card_subtype]; congr 1; ext 𝒞; simp [s]
  have hsub := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hs_card, hs_nd])
  have hmem : ℬ ∈ s.filter IsNondegenerateAltSubspace := by
    rw [hsub]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℬ⟩
  exact (Finset.mem_filter.mp hmem).2
private def deg42 : Fin 2 → AltMatrixF2 4 := ![E4 0 1, E4 0 2]
private lemma li_deg42 : LinearIndependent (ZMod 2) deg42 :=
  linearIndependent_of_linComb_ne_zero deg42 (by decide)
private lemma sc_deg42 :
    Nat.card (selfCongruenceGroup (Submodule.span (ZMod 2) (Set.range deg42))) ≤ 192 :=
  natCard_selfCongr_le_of_bound (by decide) li_deg42 (by decide +kernel)
private def seq42p : Fin 4 → (Fin 2 → AltMatrixF2 4)
  | 0 => rep42a | 1 => rep42b | 2 => rep42c | 3 => deg42
private lemma nc42 {B C : Fin 2 → AltMatrixF2 4} (hB : LinearIndependent (ZMod 2) B)
    (hC : LinearIndependent (ZMod 2) C)
    (hk : notCongrCheck 4 2 (toSeqRows B) (toSeqRows C) = true) :
    ¬ AreCongruentAltSubspaces (Submodule.span (ZMod 2) (Set.range B))
      (Submodule.span (ZMod 2) (Set.range C)) :=
  not_areCongruentAltSubspaces_of_notCongrCheck (by decide) hB hC hk
private lemma noncongr_plane4 {i j : Fin 4} (hij : i ≠ j) :
    ¬ AreCongruentAltSubspaces (Submodule.span (ZMod 2) (Set.range (seq42p i)))
      (Submodule.span (ZMod 2) (Set.range (seq42p j))) := by
  suffices hlt : ∀ a b : Fin 4, a < b → ¬ AreCongruentAltSubspaces
      (Submodule.span (ZMod 2) (Set.range (seq42p a)))
      (Submodule.span (ZMod 2) (Set.range (seq42p b))) by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact fun hc ↦ hlt j i h (areCongruentAltSubspaces_symm hc)
  intro a b hab; match a, b with
  | 0, 1 => exact nc_42ab | 0, 2 => exact nc_42ac | 1, 2 => exact nc_42bc
  | 0, 3 => exact nc42 li_rep42a li_deg42 (by decide +kernel)
  | 1, 3 => exact nc42 li_rep42b li_deg42 (by decide +kernel)
  | 2, 3 => exact nc42 li_rep42c li_deg42 (by decide +kernel)
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    exact absurd hab (by decide)
private lemma twoDimSubspace_orbits_four (𝒞 : Submodule (ZMod 2) (AltMatrixF2 4))
    (h𝒞 : Module.finrank (ZMod 2) 𝒞 = 2) :
    ∃! i : Fin 4, AreCongruentAltSubspaces 𝒞
      (Submodule.span (ZMod 2) (Set.range (seq42p i))) := by
  classical
  let reps (i : Fin 4) := Submodule.span (ZMod 2) (Set.range (seq42p i))
  have hli : ∀ i : Fin 4, LinearIndependent (ZMod 2) (seq42p i) := fun i ↦ by
    fin_cases i; exacts [li_rep42a, li_rep42b, li_rep42c, li_deg42]
  have hdim : ∀ i : Fin 4, Module.finrank (ZMod 2) (reps i) = 2 := fun i ↦ by
    rw [finrank_span_eq_card (hli i), Fintype.card_fin]
  have hscA := natCard_selfCongr_le_of_bound (by decide) li_rep42a (by decide +kernel : _ ≤ 360)
  have hscB := natCard_selfCongr_le_of_bound (by decide) li_rep42b (by decide +kernel : _ ≤ 96)
  have hscC := natCard_selfCongr_le_of_bound (by decide) li_rep42c (by decide +kernel : _ ≤ 72)
  let s : Fin 4 → ℕ | 0 => 360 | 1 => 96 | 2 => 72 | 3 => 192
  have hsc : ∀ i, Nat.card (selfCongruenceGroup (reps i)) ≤ s i := fun i ↦ by
    fin_cases i; exacts [hscA, hscB, hscC, sc_deg42]
  have hdvd : ∀ i, s i ∣ Nat.card (GL (Fin 4) (ZMod 2)) := fun i ↦ by
    fin_cases i <;> rw [card_gl_four] <;>
      [exact ⟨56, by decide⟩; exact ⟨210, by decide⟩; exact ⟨280, by decide⟩;
        exact ⟨105, by decide⟩]
  let U := Finset.univ.filter fun ℬ : Submodule (ZMod 2) (AltMatrixF2 4) ↦
    Module.finrank (ZMod 2) ℬ = 2
  let orb (i : Fin 4) := Finset.univ.filter fun ℬ ↦ AreCongruentAltSubspaces ℬ (reps i)
  have hU : U.card = 651 := by
    rw [← Nat.subtype_card U fun ℬ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)),
      card_finrank_altMatrixF2_four (k := 2) (by decide), show 6 - 2 = 4 from rfl, tCount_four_two]
  have hge (i : Fin 4) : Nat.card (GL (Fin 4) (ZMod 2)) / s i ≤ (orb i).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_orbit_ge_of_sc_le (reps i) (hsc i) (Nat.div_mul_cancel (hdvd i))
  have hsub : Finset.univ.biUnion orb ⊆ U := Finset.biUnion_subset.mpr fun i _ ℬ hℬ ↦ by
    obtain ⟨A, rfl⟩ := (Finset.mem_filter.mp hℬ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((altMatrixCongrEquiv A).submoduleMap (reps i)).symm.finrank_eq.trans (hdim i)⟩
  have hbi : (Finset.univ.biUnion orb).card = ∑ i : Fin 4, (orb i).card := Finset.card_biUnion
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ noncongr_plane4 hij
      (areCongruentAltSubspaces_trans (areCongruentAltSubspaces_symm (Finset.mem_filter.mp h1).2)
        (Finset.mem_filter.mp h2).2)
  have hsum : ∑ i : Fin 4, Nat.card (GL (Fin 4) (ZMod 2)) / s i = 651 := by
    rw [Fin.sum_univ_four, card_gl_four]; norm_num [s]
  have hbi_eq : Finset.univ.biUnion orb = U := Finset.eq_of_subset_of_card_le hsub
    (by rw [hbi, hU, ← hsum]; exact Finset.sum_le_sum fun i _ ↦ hge i)
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (by
    rw [hbi_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒞⟩)
  exact ⟨i, (Finset.mem_filter.mp hi).2, fun j hj ↦ by_contra fun hji ↦ noncongr_plane4 hji
    (areCongruentAltSubspaces_trans (areCongruentAltSubspaces_symm hj)
      (Finset.mem_filter.mp hi).2)⟩

/-- For $m = 4, d = 4$, `nondegOrbitCount 4 4 = 4`, dual via `halfTraceBilin` to the $4$ orbits
of $2$-dimensional subspaces. -/
theorem nondegOrbitCount_four_four : nondegOrbitCount 4 4 = 4 := by
  let reps4 (i : Fin 4) :=
    halfTraceBilin.orthogonal (Submodule.span (ZMod 2) (Set.range (seq42p i)))
  have hli : ∀ i : Fin 4, LinearIndependent (ZMod 2) (seq42p i) := fun i ↦ by
    fin_cases i; exacts [li_rep42a, li_rep42b, li_rep42c, li_deg42]
  have hdim4 : ∀ i : Fin 4, Module.finrank (ZMod 2) (reps4 i) = 4 := fun i ↦ by
    rw [LinearMap.BilinForm.finrank_orthogonal nondegenerate_halfTraceBilin, finrank_altMatrixF2,
      finrank_span_eq_card (hli i), Fintype.card_fin]; rfl
  have hbij : Fin 4 ≃ Quotient (nondegSubspaceSetoid 4 4) :=
    Equiv.ofBijective (fun i ↦ Quotient.mk _ ⟨reps4 i, hdim4 i,
        isNondegenerateAltSubspace_of_finrank_four (hdim4 i)⟩)
      ⟨fun _ _ hij ↦ by_contra fun hne ↦ noncongr_plane4 hne
          ((areCongruentAltSubspaces_iff_orthogonal _ _).mpr (Quotient.exact hij)), fun q ↦
        Quotient.inductionOn q fun ⟨ℬ, hℬ, _⟩ ↦ by
          have hdim2 : Module.finrank (ZMod 2) (halfTraceBilin.orthogonal ℬ) = 2 := by
            rw [LinearMap.BilinForm.finrank_orthogonal nondegenerate_halfTraceBilin,
              finrank_altMatrixF2, hℬ]; rfl
          obtain ⟨i, hi, _⟩ := twoDimSubspace_orbits_four (halfTraceBilin.orthogonal ℬ) hdim2
          have hrefl : halfTraceBilin.IsRefl := LinearMap.BilinForm.IsSymm.isRefl
            ⟨halfTraceBilin_symm⟩
          have hc4 : AreCongruentAltSubspaces ℬ (reps4 i) :=
            (areCongruentAltSubspaces_iff_orthogonal ℬ (reps4 i)).mpr (by
              simpa [reps4, LinearMap.BilinForm.orthogonal_orthogonal
                nondegenerate_halfTraceBilin hrefl] using hi)
          exact ⟨i, Quotient.sound (areCongruentAltSubspaces_symm hc4)⟩⟩
  rw [nondegOrbitCount_def, ← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For $m = 4, d = 4$, `Nat.card (Quotient (primitiveAlgIsoSetoid 4 4)) = 4`. -/
theorem natCard_primitiveAlgIso_four_four :
    Nat.card (Quotient (primitiveAlgIsoSetoid 4 4)) = 4 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_four_four]

/-- For $m = 4, d = 4$, `Nat.card (Quotient (algIsoSetoid 4 4)) = 13`. -/
theorem natCard_algIso_four_four : Nat.card (Quotient (algIsoSetoid 4 4)) = 13 := by
  rw [natCard_algIso_eq_sum_nondegOrbitCount 4 4 (by decide),
    show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    nondegOrbitCount_four_one, nondegOrbitCount_four_two, nondegOrbitCount_four_three,
    nondegOrbitCount_four_four]; norm_num
end AmbientFourDimFour

/-! ### 5. Classification for $m = 5$ ($d = 1, 2$) and $m = 6$ ($d = 1$) -/

section AmbientFiveAndSix
private def E5 (i j : Fin 5) : AltMatrixF2 5 := stdAltBasisF2 i j
private def rep52a : Fin 2 → AltMatrixF2 5 := ![E5 0 4 + E5 2 3, E5 1 4]
private def rep52b : Fin 2 → AltMatrixF2 5 := ![E5 0 3 + E5 1 3 + E5 1 4, E5 0 2 + E5 1 4 + E5 3 4]

/-- For $m = 5, d = 1$, `nondegOrbitCount 5 1 = 0`. -/
theorem nondegOrbitCount_five_one : nondegOrbitCount 5 1 = 0 :=
  nondegOrbitCount_eq_zero_of_count_eq_zero nondegAltSubspaceCount_five_one

private lemma li_rep52a : LinearIndependent (ZMod 2) rep52a :=
  linearIndependent_of_linComb_ne_zero rep52a (by decide)
private lemma li_rep52b : LinearIndependent (ZMod 2) rep52b :=
  linearIndependent_of_linComb_ne_zero rep52b (by decide)

/-- For $m = 5, d = 2$, `nondegOrbitCount 5 2 = 2` (sizes $52{,}080$ and $104{,}160$). -/
theorem nondegOrbitCount_five_two : nondegOrbitCount 5 2 = 2 := by
  have hscA := natCard_selfCongr_le_of_bound (by decide) li_rep52a (by decide +kernel : _ ≤ 192)
  have hscB := natCard_selfCongr_le_of_bound (by decide) li_rep52b (by decide +kernel : _ ≤ 96)
  have hnc := not_areCongruentAltSubspaces_of_notCongrCheck (by decide) li_rep52a li_rep52b
    (by decide +kernel)
  have hndA := isNondegenerate_span_of_bits (by decide) rep52a (by decide)
  have hndB := isNondegenerate_span_of_bits (by decide) rep52b (by decide)
  let seqs : Fin 2 → (Fin 2 → AltMatrixF2 5) := ![rep52a, rep52b]
  have hli : ∀ i : Fin 2, LinearIndependent (ZMod 2) (seqs i) := fun i ↦ by
    fin_cases i; exacts [li_rep52a, li_rep52b]
  exact (complete_orbit_partition_of_sum_eq (m := 5) (k := 2) (r := 2)
    (fun i ↦ Submodule.span (ZMod 2) (Set.range (seqs i)))
    (fun i ↦ by rw [finrank_span_eq_card (hli i), Fintype.card_fin])
    (fun i ↦ by fin_cases i; exacts [hndA, hndB])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact hnc | exact fun h ↦ hnc (areCongruentAltSubspaces_symm h))
    ![192, 96] (fun i ↦ by fin_cases i; exacts [hscA, hscB])
    (fun i ↦ by fin_cases i <;> rw [card_gl_five] <;> [exact ⟨52080, rfl⟩; exact ⟨104160, rfl⟩])
    (by rw [Fin.sum_univ_two, card_gl_five, nondegAltSubspaceCount_five_two]; norm_num)).2.2

/-- For $m = 5, d = 2$, `Nat.card (Quotient (primitiveAlgIsoSetoid 5 2)) = 2`. -/
theorem natCard_primitiveAlgIso_five_two :
    Nat.card (Quotient (primitiveAlgIsoSetoid 5 2)) = 2 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_five_two]

/-- For $m = 5, d = 2$, `Nat.card (Quotient (algIsoSetoid 5 2)) = 2`. -/
theorem natCard_algIso_five_two : Nat.card (Quotient (algIsoSetoid 5 2)) = 2 := by
  rw [natCard_algIso_eq_sum_nondegOrbitCount 5 2 (by decide),
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, nondegOrbitCount_five_one, nondegOrbitCount_five_two]

private def E6 (i j : Fin 6) : AltMatrixF2 6 := stdAltBasisF2 i j
private def J6 : AltMatrixF2 6 := E6 0 1 + E6 2 3 + E6 4 5
private def rep61 : Fin 1 → AltMatrixF2 6 := ![J6]
private lemma j6_mul_self : J6.1 * J6.1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
private def omega6 (u v : Fin 6 → ZMod 2) : ZMod 2 := u ⬝ᵥ (J6.1 *ᵥ v)
private lemma omega6_add (u v w : Fin 6 → ZMod 2) :
    omega6 u (v + w) = omega6 u v + omega6 u w := by
  simp [omega6, Matrix.mulVec_add, dotProduct_add]
private lemma omega6_sub (u v w : Fin 6 → ZMod 2) :
    omega6 u (v - w) = omega6 u v - omega6 u w := by
  simp [omega6, Matrix.mulVec_sub, dotProduct_sub]
private lemma omega6_smul (u : Fin 6 → ZMod 2) (c : ZMod 2) (v : Fin 6 → ZMod 2) :
    omega6 u (c • v) = c * omega6 u v := by simp [omega6, Matrix.mulVec_smul, dotProduct_smul]
private lemma omega6_symm (u v : Fin 6 → ZMod 2) : omega6 u v = omega6 v u := by
  dsimp [omega6]; rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
    transpose_coe_altMatrixF2]
private lemma omega6_diag (u : Fin 6 → ZMod 2) : omega6 u u = 0 := by
  simpa [omega6, Matrix.toBilin'_apply'] using mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp J6.2 u
private lemma omega6_nondeg {u : Fin 6 → ZMod 2} (hu : u ≠ 0) : ∃ w, omega6 u w = 1 := by
  have hmul : J6.1 *ᵥ u ≠ 0 := fun h0 ↦ hu (by
    have := congrArg (J6.1 *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, j6_mul_self, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hmul; simp only [Pi.zero_apply] at hi
  refine ⟨Pi.single i 1, ?_⟩; rw [omega6_symm]; change (Pi.single i 1) ⬝ᵥ (J6.1 *ᵥ u) = 1
  rw [single_dotProduct, one_mul]; generalize (J6.1 *ᵥ u) i = x at hi ⊢; revert x hi; decide
private def omega6Lin (u : Fin 6 → ZMod 2) : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := omega6 u; map_add' := omega6_add u; map_smul' := omega6_smul u
private def omega6Pair (u₀ u₁ : Fin 6 → ZMod 2) :
    (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v := ![omega6 u₀ v, omega6 u₁ v]
  map_add' _ _ := by ext i; fin_cases i <;> simp [omega6_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [omega6_smul]
private lemma natCard_subspace_fiber1 {d : ℕ} {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = d) (u : Fin 6 → ZMod 2) (hsurj : ∃ w ∈ W, omega6 u w = 1) :
    Nat.card {v : W // omega6 u v.1 = 1} = 2 ^ (d - 1) := by
  let P : W →ₗ[ZMod 2] ZMod 2 := (omega6Lin u).domRestrict W; obtain ⟨w, hw, huw⟩ := hsurj
  have hP : Function.Surjective P := fun y ↦ ⟨y • ⟨w, hw⟩, by
    change omega6 u (y • w) = y; rw [omega6_smul, huw, mul_one]⟩
  obtain ⟨v₀, hv₀⟩ := hP 1; have hv₀' : omega6 u v₀.1 = 1 := hv₀
  have hbij : {v : W // omega6 u v.1 = 1} ≃ LinearMap.ker P :=
    ⟨fun v ↦ ⟨v.1 - v₀, by
        change omega6 u (v.1.1 - v₀.1) = 0; rw [omega6_sub, v.2, hv₀', sub_self]⟩,
      fun z ↦ ⟨z.1 + v₀, by
        have hz : omega6 u z.1.1 = 0 := LinearMap.mem_ker.mp z.2
        rw [Submodule.coe_add, omega6_add, hz, hv₀', zero_add]⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  have hker := LinearMap.finrank_range_add_finrank_ker P
  rw [LinearMap.range_eq_top.mpr hP, finrank_top, Module.finrank_self, hW] at hker
  rw [Nat.card_congr hbij,
    Nat.card_congr (Module.finBasis (ZMod 2) (LinearMap.ker P)).equivFun.toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]; congr 1; omega
private lemma natCard_subspace_ne_zero {d : ℕ} {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = d) : Nat.card {v : W // v ≠ 0} = 2 ^ d - 1 := by
  classical
  have htot : Nat.card W = 2 ^ d := by
    rw [Nat.card_congr (Module.finBasis (ZMod 2) W).equivFun.toEquiv,
      Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, hW]
  have hpart : W ≃ Option {v : W // v ≠ 0} :=
    ⟨fun v ↦ if h0 : v = 0 then none else some ⟨v, h0⟩,
      fun o ↦ match o with | none => 0 | some w => w.1,
      fun v ↦ by by_cases h0 : v = 0 <;> simp [h0],
      fun o ↦ by cases o with | none => simp | some w => simp [w.2]⟩
  rw [Nat.card_congr hpart, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card] at htot; omega
private lemma finrank_inf_ker_omega6Pair {d : ℕ} {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = d) (hd : 2 ≤ d) {u₀ u₁ : Fin 6 → ZMod 2}
    (h0 : u₀ ∈ W) (h1 : u₁ ∈ W) (h01 : omega6 u₀ u₁ = 1) :
    Module.finrank (ZMod 2) ↥(W ⊓ LinearMap.ker (omega6Pair u₀ u₁)) = d - 2 := by
  let P := (omega6Pair u₀ u₁).domRestrict W
  have hsurj : Function.Surjective P := fun y ↦ ⟨y 0 • ⟨u₁, h1⟩ + y 1 • ⟨u₀, h0⟩, by
    ext i; fin_cases i
    · change omega6 u₀ (y 0 • u₁ + y 1 • u₀) = y 0
      rw [omega6_add, omega6_smul, omega6_smul, h01, omega6_diag, mul_one, mul_zero, add_zero]
    · change omega6 u₁ (y 0 • u₁ + y 1 • u₀) = y 1
      rw [omega6_add, omega6_smul, omega6_smul, omega6_diag, (omega6_symm u₁ u₀).trans h01,
        mul_zero, mul_one, zero_add]⟩
  have hker := LinearMap.finrank_range_add_finrank_ker P
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hW] at hker
  have hmap : (LinearMap.ker P).map W.subtype = W ⊓ LinearMap.ker (omega6Pair u₀ u₁) := by
    ext x; simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, P,
      LinearMap.domRestrict_apply, Submodule.coe_subtype]
    exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ ⟨v.2, hv⟩, fun ⟨hxW, hxK⟩ ↦ ⟨⟨x, hxW⟩, hxK, rfl⟩⟩
  have hfr := ((LinearMap.ker P).equivMapOfInjective W.subtype W.injective_subtype).symm.finrank_eq
  rw [← hmap, hfr]; omega
private lemma omega6_proj_step {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {a b v : Fin 6 → ZMod 2} (ha : a ∈ W) (hb : b ∈ W) (hab : omega6 a b = 1)
    (hv : v ∈ W ⊓ LinearMap.ker (omega6Pair a b)) (hsurj : ∃ w ∈ W, omega6 v w = 1) :
    ∃ w ∈ W ⊓ LinearMap.ker (omega6Pair a b), omega6 v w = 1 := by
  obtain ⟨w, hwW, hvw⟩ := hsurj
  have hav : omega6 a v = 0 := congrFun (LinearMap.mem_ker.mp hv.2) 0
  have hbv : omega6 b v = 0 := congrFun (LinearMap.mem_ker.mp hv.2) 1
  refine ⟨w + omega6 b w • a + omega6 a w • b, ⟨W.add_mem (W.add_mem hwW (W.smul_mem _ ha))
    (W.smul_mem _ hb), ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]; ext i; fin_cases i
    · change omega6 a (w + omega6 b w • a + omega6 a w • b) = 0
      simp only [omega6_add, omega6_smul, omega6_diag, mul_zero, add_zero, hab, mul_one]
      generalize omega6 a w = x; revert x; decide
    · change omega6 b (w + omega6 b w • a + omega6 a w • b) = 0
      simp only [omega6_add, omega6_smul, omega6_diag, mul_zero, add_zero,
        (omega6_symm b a).trans hab, mul_one]; generalize omega6 b w = x; revert x; decide
  · simp only [omega6_add, omega6_smul, (omega6_symm v a).trans hav,
      (omega6_symm v b).trans hbv, mul_zero, add_zero, hvw]
private lemma natCard_selfCongr_rep61_le :
    Nat.card (selfCongruenceGroup (Submodule.span (ZMod 2) (Set.range rep61))) ≤ 1451520 := by
  classical
  have hsc_J6 : ∀ A ∈ selfCongruenceGroup (Submodule.span (ZMod 2) (Set.range rep61)),
      A.val * J6.1 * A.valᵀ = J6.1 := fun A hA ↦ by
    have hmem : altMatrixCongrEquiv A J6 ∈ Submodule.span (ZMod 2) (Set.range rep61) := by
      rw [mem_selfCongruenceGroup_iff] at hA; rw [← hA]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨0, rfl⟩)
    rw [show Set.range rep61 = {J6} from by ext x; simp [rep61],
      Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc1 : c = 1 := by
      have hJ6_ne : J6 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
        have h01 := congrFun (congrFun (congrArg Subtype.val h0) 0) 1; simp [J6, E6] at h01)
      have hne : c • J6 ≠ 0 := hc ▸ (altMatrixCongrEquiv A).map_ne_zero_iff.mpr hJ6_ne
      generalize c = x at hne ⊢; revert x hne; decide
    rw [hc1, one_smul] at hc
    simpa [coe_altMatrixCongrEquiv_apply] using congrArg Subtype.val hc.symm
  have hω_rows : ∀ (A : GL (Fin 6) (ZMod 2)), A.val * J6.1 * A.valᵀ = J6.1 →
      ∀ i j : Fin 6, omega6 (A.val i) (A.val j) = J6.1 i j := fun A hA i j ↦ by
    have hij := congrFun (congrFun hA i) j
    change (∑ a : Fin 6, (∑ b : Fin 6, A.val i b * J6.1 b a) * A.val j a) = J6.1 i j at hij
    rw [← hij]; simp only [omega6, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring
  have hrow_ne : ∀ (A : GL (Fin 6) (ZMod 2)) (i : Fin 6), A.val i ≠ 0 := fun A i h0 ↦ by
    have h1 := congrFun (congrFun (Units.mul_inv A) i) i; simp [Matrix.mul_apply, h0] at h1
  let W0 : Submodule (ZMod 2) (Fin 6 → ZMod 2) := ⊤
  let W₂ (v0 v1 : Fin 6 → ZMod 2) := W0 ⊓ LinearMap.ker (omega6Pair v0 v1)
  let W₄ (v0 v1 v2 v3 : Fin 6 → ZMod 2) := W₂ v0 v1 ⊓ LinearMap.ker (omega6Pair v2 v3)
  let V0 := {v : W0 // v ≠ 0}
  let V1 (v0 : V0) := {v : W0 // omega6 v0.1.1 v.1 = 1}
  let V2 (v0 : V0) (v1 : V1 v0) := {v : W₂ v0.1.1 v1.1.1 // v ≠ 0}
  let V3 (v0 : V0) (v1 : V1 v0) (v2 : V2 v0 v1) :=
    {v : W₂ v0.1.1 v1.1.1 // omega6 v2.1.1 v.1 = 1}
  let V4 (v0 : V0) (v1 : V1 v0) (v2 : V2 v0 v1) (v3 : V3 v0 v1 v2) :=
    {v : W₄ v0.1.1 v1.1.1 v2.1.1 v3.1.1 // v ≠ 0}
  let V5 (v0 : V0) (v1 : V1 v0) (v2 : V2 v0 v1) (v3 : V3 v0 v1 v2) (v4 : V4 v0 v1 v2 v3) :=
    {v : W₄ v0.1.1 v1.1.1 v2.1.1 v3.1.1 // omega6 v4.1.1 v.1 = 1}
  let T := Σ (v0 : V0) (v1 : V1 v0) (v2 : V2 v0 v1) (v3 : V3 v0 v1 v2)
    (v4 : V4 v0 v1 v2 v3), V5 v0 v1 v2 v3 v4
  let mkK {u₀ u₁ x : Fin 6 → ZMod 2} (h0 : omega6 u₀ x = 0) (h1 : omega6 u₁ x = 0) :
      x ∈ LinearMap.ker (omega6Pair u₀ u₁) := by
    rw [LinearMap.mem_ker]; ext i; fin_cases i <;> [exact h0; exact h1]
  let φ : selfCongruenceGroup (Submodule.span (ZMod 2) (Set.range rep61)) → T := fun ⟨A, hA⟩ ↦
    have hr := hω_rows A (hsc_J6 A hA)
    ⟨⟨⟨A.val 0, trivial⟩, fun h ↦ hrow_ne A 0 (congrArg Subtype.val h)⟩,
     ⟨⟨A.val 1, trivial⟩, hr 0 1⟩,
     ⟨⟨A.val 2, trivial, mkK (hr 0 2) (hr 1 2)⟩, fun h ↦ hrow_ne A 2 (congrArg Subtype.val h)⟩,
     ⟨⟨A.val 3, trivial, mkK (hr 0 3) (hr 1 3)⟩, hr 2 3⟩,
     ⟨⟨A.val 4, ⟨trivial, mkK (hr 0 4) (hr 1 4)⟩, mkK (hr 2 4) (hr 3 4)⟩,
       fun h ↦ hrow_ne A 4 (congrArg Subtype.val h)⟩,
     ⟨⟨A.val 5, ⟨trivial, mkK (hr 0 5) (hr 1 5)⟩, mkK (hr 2 5) (hr 3 5)⟩, hr 4 5⟩⟩
  have hinj : Function.Injective φ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext <| Units.ext <|
    Matrix.ext fun i j ↦ by
      fin_cases i
      · exact congrFun (congrArg (fun x : T ↦ x.1.1.1) h) j
      · exact congrFun (congrArg (fun x : T ↦ x.2.1.1.1) h) j
      · exact congrFun (congrArg (fun x : T ↦ x.2.2.1.1.1) h) j
      · exact congrFun (congrArg (fun x : T ↦ x.2.2.2.1.1.1) h) j
      · exact congrFun (congrArg (fun x : T ↦ x.2.2.2.2.1.1.1) h) j
      · exact congrFun (congrArg (fun x : T ↦ x.2.2.2.2.2.1.1) h) j
  refine (Nat.card_le_card_of_injective φ hinj).trans_eq ?_
  have htop : Module.finrank (ZMod 2) W0 = 6 := by rw [finrank_top, Module.finrank_fin_fun]
  have hw2 (v0 : V0) (v1 : V1 v0) : Module.finrank (ZMod 2) (W₂ v0.1.1 v1.1.1) = 4 :=
    finrank_inf_ker_omega6Pair htop (by decide) v0.1.2 v1.1.2 v1.2
  have hw4 (v0 : V0) (v1 : V1 v0) (v2 : V2 v0 v1) (v3 : V3 v0 v1 v2) :
      Module.finrank (ZMod 2) (W₄ v0.1.1 v1.1.1 v2.1.1 v3.1.1) = 2 :=
    finrank_inf_ker_omega6Pair (hw2 v0 v1) (by decide) v2.1.2 v3.1.2 v3.2
  have hs0 (u : Fin 6 → ZMod 2) (hu : u ≠ 0) : ∃ w ∈ W0, omega6 u w = 1 :=
    let ⟨w, hw⟩ := omega6_nondeg hu; ⟨w, trivial, hw⟩
  have hs1 (v0 : V0) : ∃ w ∈ W0, omega6 v0.1.1 w = 1 := hs0 v0.1.1 (fun h ↦ v0.2 (Subtype.ext h))
  have hs3 (v0 : V0) (v1 : V1 v0) (v2 : V2 v0 v1) :
      ∃ w ∈ W₂ v0.1.1 v1.1.1, omega6 v2.1.1 w = 1 :=
    omega6_proj_step v0.1.2 v1.1.2 v1.2 v2.1.2 (hs0 _ (fun h ↦ v2.2 (Subtype.ext h)))
  have hs5 (v0 : V0) (v1 : V1 v0) (v2 : V2 v0 v1) (v3 : V3 v0 v1 v2) (v4 : V4 v0 v1 v2 v3) :
      ∃ w ∈ W₄ v0.1.1 v1.1.1 v2.1.1 v3.1.1, omega6 v4.1.1 w = 1 :=
    omega6_proj_step v2.1.2 v3.1.2 v3.2 v4.1.2
      (omega6_proj_step v0.1.2 v1.1.2 v1.2 v4.1.2.1 (hs0 _ (fun h ↦ v4.2 (Subtype.ext h))))
  simp only [T, V0, V1, V2, V3, V4, V5, Nat.card_sigma,
    natCard_subspace_fiber1 (hw4 _ _ _ _) _ (hs5 _ _ _ _ _),
    natCard_subspace_ne_zero (hw4 _ _ _ _), natCard_subspace_fiber1 (hw2 _ _) _ (hs3 _ _ _),
    natCard_subspace_ne_zero (hw2 _ _), natCard_subspace_fiber1 htop _ (hs1 _),
    natCard_subspace_ne_zero htop, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul]; norm_num

/-- For $m = 6, d = 1$, `nondegOrbitCount 6 1 = 1` (size $13{,}888$, stabilizer $1{,}451{,}520$). -/
theorem nondegOrbitCount_six_one : nondegOrbitCount 6 1 = 1 := by
  have hli := linearIndependent_of_linComb_ne_zero rep61 (by decide)
  exact (complete_orbit_partition_of_sum_eq (m := 6) (k := 1) (r := 1)
    (fun _ ↦ Submodule.span (ZMod 2) (Set.range rep61))
    (fun _ ↦ by rw [finrank_span_eq_card hli, Fintype.card_fin])
    (fun _ ↦ isNondegenerate_span_of_bits (by decide) rep61 (by decide))
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij)
    (fun _ ↦ 1451520) (fun _ ↦ natCard_selfCongr_rep61_le)
    (fun _ ↦ by rw [natCard_generalLinearGroup_six]; exact ⟨13888, rfl⟩)
    (by rw [Fin.sum_univ_one, natCard_generalLinearGroup_six,
      nondegAltSubspaceCount_six_one])).2.2

/-- For $m = 6, d = 1$, `Nat.card (Quotient (primitiveAlgIsoSetoid 6 1)) = 1`. -/
theorem natCard_primitiveAlgIso_six_one :
    Nat.card (Quotient (primitiveAlgIsoSetoid 6 1)) = 1 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_six_one]

/-- For $m = 6, d = 1$, `Nat.card (Quotient (algIsoSetoid 6 1)) = 1`. -/
theorem natCard_algIso_six_one : Nat.card (Quotient (algIsoSetoid 6 1)) = 1 := by
  rw [natCard_algIso_eq_sum_nondegOrbitCount 6 1 (by decide),
    show Finset.Icc 1 1 = {1} from by decide, Finset.sum_singleton, nondegOrbitCount_six_one]
end AmbientFiveAndSix

end Papers.arxiv_2510_05848
