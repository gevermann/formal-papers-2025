module

/- Source paper attribution (adapted work): Mohsen Ben Abdallah and Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294 (https://arxiv.org/abs/2512.04294), DOI:
   10.1016/j.geomphys.2026.105833, Copyright © 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Adapted/modified into Lean 4 formalization; no endorsement implied. -/

public import PaperLib.Algebra.Lie.KupershmidtOperator.TensorCYBE
public import Papers.arxiv_2512_04294.Derivations
public import Papers.arxiv_2512_04294.PreLieDendriform

/-!
# Ideal Lattice, Pre-Lie Non-Isomorphism, and Classical Yang--Baxter Solutions

Classification of the Lie ideal lattice of `ModifiedWitt ℂ`, non-isomorphism of the induced
pre-Lie commutator and graded super-commutator algebras for homogeneous odd weight-zero
Rota--Baxter operators `oddOp k f g`, and finite-support classical Yang--Baxter $r$-matrices.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.odd_ideal_le_grading_one`,
  `Papers.arxiv_2512_04294.ModifiedWitt.ideal_eq_bot_or_grading_one_or_top`: classification of
  all Lie ideals of `ModifiedWitt ℂ` as `⊥`, `grading ℂ 1`, or `⊤`.
- `Papers.arxiv_2512_04294.ModifiedWitt.not_exists_lieEquiv_bilinLie_rbPreLieMul_gZero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_exists_lieEquiv_bilinLie_rbPreLieMul_fZero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_exists_lieEquiv_bilinLie_rbPreLieMul_oddOp`:
  non-existence of a Lie algebra isomorphism between `ModifiedWitt ℂ` and the commutator Lie
  algebra `LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul (oddOp k f g)))` across all
  branches of `(k, f, g)`.
- `Papers.arxiv_2512_04294.ModifiedWitt.superCommBracket`,
  `Papers.arxiv_2512_04294.ModifiedWitt.superCommBracket_def`,
  `Papers.arxiv_2512_04294.ModifiedWitt.superCommBracket_apply_of_mem`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_exists_graded_commutator_iso_oddOp`: graded
  super-commutator `x ▷ y - (-1)^{|x||y|} y ▷ x` and non-isomorphism with `ModifiedWitt ℂ` for
  every weight-zero Rota--Baxter operator `oddOp k f g`.
- `Papers.arxiv_2512_04294.ModifiedWitt.rbRMatrixFin`,
  `Papers.arxiv_2512_04294.ModifiedWitt.rbRMatrixFin_def`,
  `Papers.arxiv_2512_04294.ModifiedWitt.rbRMatrixFin_one_deltaZero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.rbRMatrixFin_one_deltaZero_ne_zero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.satisfiesCYBE_c_smul_L_succ_tmul_G`,
  `Papers.arxiv_2512_04294.ModifiedWitt.satisfiesCYBE_one_zero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.satisfiesCYBE_zero_neg_one`: finite-support $r$-matrices
  and solutions of the classical Yang--Baxter equation.

## Source correspondence (`main.tex`)

- Section 3 and Section 6 (`main.tex:601-612`): `rbRMatrixFin`,
  `rbRMatrixFin_one_deltaZero`, `rbRMatrixFin_one_deltaZero_ne_zero`,
  `satisfiesCYBE_c_smul_L_succ_tmul_G`, `satisfiesCYBE_one_zero`, `satisfiesCYBE_zero_neg_one`.
- Section 5 (`\label{prop:pre-lie}`, `main.tex:415-421`): `odd_ideal_le_grading_one`,
  `ideal_eq_bot_or_grading_one_or_top`, `not_exists_lieEquiv_bilinLie_rbPreLieMul_gZero`,
  `not_exists_lieEquiv_bilinLie_rbPreLieMul_fZero`,
  `not_exists_lieEquiv_bilinLie_rbPreLieMul_oddOp`, `superCommBracket`, and
  `not_exists_graded_commutator_iso_oddOp`.
-/

@[expose] public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

open scoped TensorProduct

section IdealLattice

private lemma lie_eq_zero_of_mem_one {R : Type*} [CommRing R] {x y : ModifiedWitt R}
    (hx : x ∈ grading R 1) (hy : y ∈ grading R 1) : ⁅x, y⁆ = 0 := by
  rw [eq_sum x, eq_sum y, mem_grading_one_iff.mp hx, mem_grading_one_iff.mp hy]
  simp [Finsupp.sum, sum_lie, lie_sum, smul_lie, lie_smul]

private lemma bracket_mem_one_of_mem_one_left {R : Type*} [CommRing R] {x : ModifiedWitt R}
    (hx : x ∈ grading R 1) (y : ModifiedWitt R) : ⁅x, y⁆ ∈ grading R 1 := by
  rw [← Superalgebra.proj_zero_add_proj_one (grading R) y, lie_add,
    lie_eq_zero_of_mem_one hx (Superalgebra.proj_mem (grading R) 1 y), add_zero]
  simpa only [← lieSuperalgebra_bracket_eq, add_zero] using
    LieSuperalgebra.bracket_mem_grading hx (Superalgebra.proj_mem (grading R) 0 y)

/-- Any Lie ideal of `ModifiedWitt ℂ` containing a nonzero element of `grading ℂ 1` contains all
of `grading ℂ 1`. -/
theorem odd_ideal_le_grading_one {J : Submodule ℂ (ModifiedWitt ℂ)}
    (hJ : ∀ x ∈ J, ∀ y : ModifiedWitt ℂ, ⁅x, y⁆ ∈ J)
    {z : ModifiedWitt ℂ} (hzJ : z ∈ J) (hz1 : z ∈ grading ℂ 1) (hz0 : z ≠ 0) :
    grading ℂ 1 ≤ J := by
  have hexists : ∀ (n : ℕ) (w : ModifiedWitt ℂ),
      w ∈ J → w ∈ grading ℂ 1 → w ≠ 0 → w.oddPart.support.card ≤ n →
        ∃ r : ℤ, G ℂ r ∈ J := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hwJ hw1 hw0 hcard
      have hne : w.oddPart.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
        intro he
        exact hw0 (by ext <;> simp [mem_grading_one_iff.mp hw1, he])
      obtain ⟨r₀, hr₀⟩ := hne
      by_cases hsub : ∀ r ∈ w.oddPart.support, r = r₀
      · have hw_eq : w = w.oddPart r₀ • G ℂ r₀ := by
          conv_lhs => rw [eq_sum w, mem_grading_one_iff.mp hw1, Finsupp.sum_zero_index, zero_add]
          rw [Finsupp.sum]
          refine Finset.sum_eq_single r₀ ?_ ?_
          · intro r hr hne
            exact absurd (hsub r hr) hne
          · intro hr
            exact absurd hr₀ hr
        have hnz : w.oddPart r₀ ≠ 0 := Finsupp.mem_support_iff.mp hr₀
        have hG : G ℂ r₀ = (w.oddPart r₀)⁻¹ • w := by
          conv_rhs => rhs; rw [hw_eq]
          rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
        exact ⟨r₀, hG ▸ Submodule.smul_mem J _ hwJ⟩
      · push Not at hsub
        obtain ⟨r₁, hr₁, hr₁ne⟩ := hsub
        let w' : ModifiedWitt ℂ := ⁅L ℂ 0, w⁆ + ((r₁ + 1 : ℤ) : ℂ) • w
        have hw'J : w' ∈ J := by
          have hL0 : ⁅L ℂ 0, w⁆ ∈ J := by
            rw [← lie_skew]
            exact neg_mem (hJ w hwJ (L ℂ 0))
          exact add_mem hL0 (Submodule.smul_mem J _ hwJ)
        have hw'1 : w' ∈ grading ℂ 1 := by
          rw [mem_grading_one_iff]
          ext j
          simp only [w', add_evenPart, smul_evenPart, Finsupp.coe_add, Pi.add_apply,
            Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            (lie_L_zero_evenPart_oddPart w j).1, mem_grading_one_iff.mp hw1,
            Finsupp.coe_zero, Pi.zero_apply, mul_zero, add_zero]
        have hcoeff (j : ℤ) : w'.oddPart j = ((r₁ - j : ℤ) : ℂ) * w.oddPart j := by
          simp only [w', add_oddPart, smul_oddPart, Finsupp.coe_add, Pi.add_apply,
            Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, (lie_L_zero_evenPart_oddPart w j).2]
          push_cast; ring
        have hw'r₁ : w'.oddPart r₁ = 0 := by simp [hcoeff]
        have hw'r₀ : w'.oddPart r₀ ≠ 0 := by
          rw [hcoeff]
          refine mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (Finsupp.mem_support_iff.mp hr₀)
        have hw'0 : w' ≠ 0 := fun h ↦ hw'r₀ (by simp [h])
        have hsupp : w'.oddPart.support ⊆ w.oddPart.support.erase r₁ := by
          intro j hj
          rw [Finsupp.mem_support_iff, hcoeff] at hj
          refine Finset.mem_erase.mpr ⟨?_, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hj)⟩
          intro hjr
          subst hjr
          simp at hj
        have hlt : w'.oddPart.support.card < w.oddPart.support.card :=
          (Finset.card_le_card hsupp).trans_lt (Finset.card_erase_lt_of_mem hr₁)
        exact ih w'.oddPart.support.card (hlt.trans_le hcard) w' hw'J hw'1 hw'0 le_rfl
  obtain ⟨r₀, hr₀⟩ := hexists z.oddPart.support.card z hzJ hz1 hz0 le_rfl
  have hstep : ∀ (a b : ℤ), G ℂ a ∈ J → b ≠ 2 * a + 1 → G ℂ b ∈ J := by
    intro a b haJ hb
    have hmem : ⁅L ℂ (b - a), G ℂ a⁆ ∈ J := by
      rw [← lie_skew]
      exact neg_mem (hJ (G ℂ a) haJ (L ℂ (b - a)))
    rw [lie_L_G, show b - a + a = b by omega] at hmem
    have hne : ((b - a - a - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hG : G ℂ b = ((b - a - a - 1 : ℤ) : ℂ)⁻¹ • (((b - a - a - 1 : ℤ) : ℂ) • G ℂ b) := by
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact hG ▸ Submodule.smul_mem J _ hmem
  have h2r₀ : G ℂ (2 * r₀ + 1) ∈ J := by
    by_cases hr₁ : r₀ = 1
    · subst hr₁
      have hG3 : G ℂ 0 ∈ J := hstep 1 0 hr₀ (by omega)
      exact hstep 0 3 hG3 (by omega)
    · have hGr : G ℂ (r₀ + 2) ∈ J := hstep r₀ (r₀ + 2) hr₀ (by omega)
      exact hstep (r₀ + 2) (2 * r₀ + 1) hGr (by omega)
  have hGall : ∀ r : ℤ, G ℂ r ∈ J := fun r ↦ by
    by_cases hr : r = 2 * r₀ + 1
    · exact hr ▸ h2r₀
    · exact hstep r₀ r hr₀ hr
  intro x hx
  rw [eq_sum x, mem_grading_one_iff.mp hx, Finsupp.sum_zero_index, zero_add]
  exact sum_mem fun r _ ↦ Submodule.smul_mem J _ (hGall r)

/-- Classification of Lie ideals of `ModifiedWitt ℂ`: every submodule closed under the Lie
bracket is `⊥`, `grading ℂ 1`, or `⊤`. -/
theorem ideal_eq_bot_or_grading_one_or_top {J : Submodule ℂ (ModifiedWitt ℂ)}
    (hJ : ∀ x ∈ J, ∀ y : ModifiedWitt ℂ, ⁅x, y⁆ ∈ J) :
    J = ⊥ ∨ J = grading ℂ 1 ∨ J = ⊤ := by
  by_cases hbot : J = ⊥
  · exact Or.inl hbot
  by_cases hle : J ≤ grading ℂ 1
  · right; left
    refine le_antisymm hle ?_
    have hex : ∃ z ∈ J, z ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.mpr fun z hz ↦ h z hz)
    obtain ⟨z, hzJ, hz0⟩ := hex
    exact odd_ideal_le_grading_one hJ hzJ (hle hzJ) hz0
  · right; right
    rw [IsConcreteLE.not_le_iff_exists] at hle
    obtain ⟨z, hzJ, hz1⟩ := hle
    have hiso : ∀ (n : ℕ) (w : ModifiedWitt ℂ),
        w ∈ J → w ∉ grading ℂ 1 → w.evenPart.support.card ≤ n →
          ∃ m₀ : ℤ, ∃ c : ℂ, ∃ u ∈ grading ℂ 1, c ≠ 0 ∧ c • L ℂ m₀ + u ∈ J := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro w hwJ hw1 hcard
        have hne : w.evenPart.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
          intro he
          exact hw1 (mem_grading_one_iff.mpr he)
        obtain ⟨m₀, hm₀⟩ := hne
        by_cases hsub : ∀ m ∈ w.evenPart.support, m = m₀
        · let u : ModifiedWitt ℂ := ⟨0, w.oddPart⟩
          have hu1 : u ∈ grading ℂ 1 := by simp [u]
          have hw_eq : w = w.evenPart m₀ • L ℂ m₀ + u := by
            conv_lhs => rw [eq_sum w]
            congr 1
            · rw [Finsupp.sum]
              refine Finset.sum_eq_single m₀ ?_ ?_
              · intro m hm hne
                exact absurd (hsub m hm) hne
              · intro hm
                exact absurd hm₀ hm
            · ext j
              · simp [u, Finsupp.sum, finset_sum_evenPart, G_evenPart]
              · have hs : (w.oddPart.sum fun n c ↦ c • G ℂ n) = u := by
                  conv_rhs => rw [eq_sum u]
                  simp [u, Finsupp.sum]
                rw [hs]
          exact ⟨m₀, w.evenPart m₀, u, hu1, Finsupp.mem_support_iff.mp hm₀, hw_eq ▸ hwJ⟩
        · push Not at hsub
          obtain ⟨m₁, hm₁, hm₁ne⟩ := hsub
          let w' : ModifiedWitt ℂ := ⁅L ℂ 0, w⁆ + (m₁ : ℂ) • w
          have hw'J : w' ∈ J := by
            have hL0 : ⁅L ℂ 0, w⁆ ∈ J := by
              rw [← lie_skew]
              exact neg_mem (hJ w hwJ (L ℂ 0))
            exact add_mem hL0 (Submodule.smul_mem J _ hwJ)
          have hcoeff (j : ℤ) : w'.evenPart j = ((m₁ - j : ℤ) : ℂ) * w.evenPart j := by
            simp only [w', add_evenPart, smul_evenPart, Finsupp.coe_add, Pi.add_apply,
              Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, (lie_L_zero_evenPart_oddPart w j).1]
            push_cast; ring
          have hw'm₁ : w'.evenPart m₁ = 0 := by simp [hcoeff]
          have hw'm₀ : w'.evenPart m₀ ≠ 0 := by
            rw [hcoeff]
            refine mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (Finsupp.mem_support_iff.mp hm₀)
          have hw'1 : w' ∉ grading ℂ 1 := fun h ↦
            hw'm₀ (by rw [mem_grading_one_iff.mp h, Finsupp.coe_zero, Pi.zero_apply])
          have hsupp : w'.evenPart.support ⊆ w.evenPart.support.erase m₁ := by
            intro j hj
            rw [Finsupp.mem_support_iff, hcoeff] at hj
            refine Finset.mem_erase.mpr ⟨?_, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hj)⟩
            intro hjm
            subst hjm
            simp at hj
          have hlt : w'.evenPart.support.card < w.evenPart.support.card :=
            (Finset.card_le_card hsupp).trans_lt (Finset.card_erase_lt_of_mem hm₁)
          exact ih w'.evenPart.support.card (hlt.trans_le hcard) w' hw'J hw'1 le_rfl
    obtain ⟨m₀, c, u, hu1, hc0, hmem⟩ := hiso z.evenPart.support.card z hzJ hz1 le_rfl
    have hbr : ⁅c • L ℂ m₀ + u, G ℂ (m₀ - 2)⁆ ∈ J := hJ _ hmem (G ℂ (m₀ - 2))
    rw [add_lie, smul_lie, lie_L_G, lie_eq_zero_of_mem_one hu1 (G_mem_one _), add_zero,
      show m₀ - (m₀ - 2) - 1 = 1 by omega, show m₀ + (m₀ - 2) = 2 * m₀ - 2 by omega,
      Int.cast_one, one_smul] at hbr
    have hG_mem : G ℂ (2 * m₀ - 2) ∈ J := by
      have hG : G ℂ (2 * m₀ - 2) = c⁻¹ • (c • G ℂ (2 * m₀ - 2)) := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      exact hG ▸ Submodule.smul_mem J _ hbr
    have h1_le : grading ℂ 1 ≤ J :=
      odd_ideal_le_grading_one hJ hG_mem (G_mem_one _) (G_ne_zero _)
    have hL_mem : L ℂ m₀ ∈ J := by
      have hsub : c • L ℂ m₀ ∈ J := by
        have h : c • L ℂ m₀ = (c • L ℂ m₀ + u) - u := by abel
        exact h ▸ sub_mem hmem (h1_le hu1)
      have hL : L ℂ m₀ = c⁻¹ • (c • L ℂ m₀) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      exact hL ▸ Submodule.smul_mem J _ hsub
    have hLstep : ∀ (a b : ℤ), L ℂ a ∈ J → b ≠ 2 * a → L ℂ b ∈ J := by
      intro a b haJ hb
      have hm : ⁅L ℂ (b - a), L ℂ a⁆ ∈ J := by
        rw [← lie_skew]
        exact neg_mem (hJ (L ℂ a) haJ (L ℂ (b - a)))
      rw [lie_L_L, show b - a + a = b by omega] at hm
      have hne : ((b - a - a : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hL : L ℂ b = ((b - a - a : ℤ) : ℂ)⁻¹ • (((b - a - a : ℤ) : ℂ) • L ℂ b) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact hL ▸ Submodule.smul_mem J _ hm
    have h2m₀ : L ℂ (2 * m₀) ∈ J := by
      by_cases hm₁ : m₀ = 1
      · subst hm₁
        have hL0 : L ℂ 0 ∈ J := hLstep 1 0 hL_mem (by omega)
        exact hLstep 0 2 hL0 (by omega)
      · have hLm : L ℂ (m₀ + 1) ∈ J := hLstep m₀ (m₀ + 1) hL_mem (by omega)
        exact hLstep (m₀ + 1) (2 * m₀) hLm (by omega)
    have hLall : ∀ m : ℤ, L ℂ m ∈ J := fun m ↦ by
      by_cases hm : m = 2 * m₀
      · exact hm ▸ h2m₀
      · exact hLstep m₀ m hL_mem hm
    rw [eq_top_iff]
    intro x _
    rw [eq_sum x]
    exact add_mem
      (sum_mem fun m _ ↦ Submodule.smul_mem J _ (hLall m))
      (sum_mem fun n _ ↦ h1_le (Submodule.smul_mem _ _ (G_mem_one n)))

end IdealLattice

section PreLieNonIsomorphism

private lemma exists_zero_of_isGG {k : ℤ} {g : ℤ → ℂ} (hg : IsGG k g) : ∃ r : ℤ, g r = 0 := by
  by_cases h0 : g 0 = 0
  · exact ⟨0, h0⟩
  · by_cases hk : k = 1
    · subst hk
      refine ⟨1, ?_⟩
      by_contra hg1
      have hfund := eq_fundamental hg hg1
      norm_num at hfund
      exact hg1 hfund
    · exact ⟨1 - k, lem_gStructure_partTwo_repaired hg h0 hk⟩

private lemma ker_bilinLie_isIdeal {P : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ}
    (hRB : IsWeightZeroRotaBaxter P)
    (hadm : LinearMap.IsLieAdmissible (rbPreLieMul P)) :
    let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _) hadm
    ∀ u ∈ (LinearMap.ker P).comap
        (LinearMap.ofBilinLie (LinearMap.commBracket (rbPreLieMul P))).toLinearMap,
      ∀ v, ⁅u, v⁆ ∈ (LinearMap.ker P).comap
        (LinearMap.ofBilinLie (LinearMap.commBracket (rbPreLieMul P))).toLinearMap := by
  intro _ u hu v
  change P ⁅u, v⁆.val = 0
  have hcomm : ⁅P u.val, v.val⁆ - ⁅P v.val, u.val⁆ = ⁅P u.val, v.val⁆ + ⁅u.val, P v.val⁆ := by
    rw [← lie_skew (P v.val) u.val, sub_neg_eq_add]
  simp only [LinearMap.BilinLie.lie_val, LinearMap.commBracket_apply, rbPreLieMul_apply,
    hcomm, ← hRB.map_bracket u.val v.val]
  rw [show P u.val = 0 from hu, zero_lie]

private lemma comap_grading_one_bilinLie_isIdeal {P : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ}
    (hRB : IsWeightZeroRotaBaxter P)
    (hadm : LinearMap.IsLieAdmissible (rbPreLieMul P)) :
    let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _) hadm
    ∀ u ∈ ((grading ℂ 1).comap P).comap
        (LinearMap.ofBilinLie (LinearMap.commBracket (rbPreLieMul P))).toLinearMap,
      ∀ v, ⁅u, v⁆ ∈ ((grading ℂ 1).comap P).comap
        (LinearMap.ofBilinLie (LinearMap.commBracket (rbPreLieMul P))).toLinearMap := by
  intro _ u hu v
  change P ⁅u, v⁆.val ∈ grading ℂ 1
  have hcomm : ⁅P u.val, v.val⁆ - ⁅P v.val, u.val⁆ = ⁅P u.val, v.val⁆ + ⁅u.val, P v.val⁆ := by
    rw [← lie_skew (P v.val) u.val, sub_neg_eq_add]
  simp only [LinearMap.BilinLie.lie_val, LinearMap.commBracket_apply, rbPreLieMul_apply,
    hcomm, ← hRB.map_bracket u.val v.val]
  exact bracket_mem_one_of_mem_one_left (show P u.val ∈ grading ℂ 1 from hu) (P v.val)

private lemma comap_ideal_eq_grading_one {P : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ}
    (hadm : LinearMap.IsLieAdmissible (rbPreLieMul P)) :
    let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _) hadm
    let _ := LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self _) hadm
    ∀ (φ : ModifiedWitt ℂ ≃ₗ⁅ℂ⁆
            LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P)))
      (I : Submodule ℂ (LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P)))),
      (∀ u ∈ I, ∀ v, ⁅u, v⁆ ∈ I) →
      ∀ {u₀ u₁ : LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))},
        u₀ ∈ I → u₀ ≠ 0 → u₁ ∉ I →
        I.comap φ.toLinearMap = grading ℂ 1 := by
  intro _ _ φ I hI u₀ u₁ hu₀ hu₀_ne hu₁
  have hJ_ideal : ∀ x ∈ I.comap φ.toLinearMap, ∀ y, ⁅x, y⁆ ∈ I.comap φ.toLinearMap :=
    fun x hx y ↦ by
      change φ ⁅x, y⁆ ∈ I
      rw [φ.map_lie]
      exact hI (φ x) hx (φ y)
  have hne_bot : I.comap φ.toLinearMap ≠ ⊥ := by
    intro hbot
    have hpre : φ.symm u₀ ∈ I.comap φ.toLinearMap := by simpa using hu₀
    rw [hbot, Submodule.mem_bot] at hpre
    exact hu₀_ne (by simpa using congrArg φ hpre)
  have hne_top : I.comap φ.toLinearMap ≠ ⊤ := by
    intro htop
    have hpre : φ.symm u₁ ∈ I.comap φ.toLinearMap := htop.symm ▸ trivial
    exact hu₁ (by simpa using hpre)
  rcases ideal_eq_bot_or_grading_one_or_top hJ_ideal with h | h | h
  · exact absurd h hne_bot
  · exact h
  · exact absurd h hne_top

/-- When `g = 0`, the Lie algebra `BilinLie (commBracket (rbPreLieMul (oddOp k f 0)))` is
2-step nilpotent and therefore cannot be isomorphic to `ModifiedWitt ℂ`. -/
theorem not_exists_lieEquiv_bilinLie_rbPreLieMul_gZero (k : ℤ) (f : ℤ → ℂ) :
    let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _)
      (isLieAdmissible_rbPreLieMul (isWeightZeroRotaBaxter_oddOp_gZero k f))
    let _ := LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self _)
      (isLieAdmissible_rbPreLieMul (isWeightZeroRotaBaxter_oddOp_gZero k f))
    ¬ Nonempty (ModifiedWitt ℂ ≃ₗ⁅ℂ⁆
        LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul (oddOp (R := ℂ) k f 0)))) := by
  let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _)
    (isLieAdmissible_rbPreLieMul (isWeightZeroRotaBaxter_oddOp_gZero k f))
  let _ := LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self _)
    (isLieAdmissible_rbPreLieMul (isWeightZeroRotaBaxter_oddOp_gZero k f))
  dsimp only
  rintro ⟨φ⟩
  have htriple : ∀ u v w :
      LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul (oddOp (R := ℂ) k f 0))),
      ⁅⁅u, v⁆, w⁆ = 0 := by
    intro u v w
    apply LinearMap.BilinLie.ext
    simp only [LinearMap.BilinLie.lie_val, LinearMap.BilinLie.zero_val, LinearMap.commBracket_apply,
      map_sub, LinearMap.sub_apply, (rbPreLieMul_oddOp_gZero_triple_zero k f _ _ _).1,
      (rbPreLieMul_oddOp_gZero_triple_zero k f _ _ _).2, sub_self]
  have hW := htriple (φ (L ℂ 1)) (φ (L ℂ 0)) (φ (L ℂ 0))
  rw [← φ.map_lie, ← φ.map_lie] at hW
  have h0 : ⁅⁅L ℂ 1, L ℂ 0⁆, L ℂ 0⁆ = 0 := φ.injective (by simpa using hW)
  simp only [lie_L_L, sub_zero, add_zero, Int.cast_one, one_smul] at h0
  exact L_ne_zero 1 h0

/-- When `f = 0` and `oddOp k 0 g` is a weight-zero Rota--Baxter operator, the Lie algebra
`BilinLie (commBracket (rbPreLieMul (oddOp k 0 g)))` is never isomorphic to `ModifiedWitt ℂ`. -/
theorem not_exists_lieEquiv_bilinLie_rbPreLieMul_fZero (k : ℤ) (g : ℤ → ℂ)
    (hRB : IsWeightZeroRotaBaxter (oddOp (R := ℂ) k 0 g)) :
    let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _)
      (isLieAdmissible_rbPreLieMul hRB)
    let _ := LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self _)
      (isLieAdmissible_rbPreLieMul hRB)
    ¬ Nonempty (ModifiedWitt ℂ ≃ₗ⁅ℂ⁆
        LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul (oddOp (R := ℂ) k 0 g)))) := by
  let P : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ := oddOp (R := ℂ) k 0 g
  let hadm := isLieAdmissible_rbPreLieMul hRB
  let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _) hadm
  let _ := LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self _) hadm
  dsimp only
  rintro ⟨φ⟩
  by_cases hg0 : ∀ m : ℤ, g m = 0
  · have hP0 : P = 0 := linearMap_ext_LG (fun _ ↦ by simp [P]) (fun n ↦ by simp [P, hg0])
    have hbr0 : ∀ u v : LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P)),
        ⁅u, v⁆ = 0 := fun u v ↦ LinearMap.BilinLie.ext (by simp [LinearMap.commBracket_apply, hP0])
    have hW := hbr0 (φ (L ℂ 1)) (φ (L ℂ 0))
    rw [← φ.map_lie] at hW
    have hL10 : ⁅L ℂ 1, L ℂ 0⁆ = 0 := φ.injective (by simpa using hW)
    simp only [lie_L_L, sub_zero, add_zero, Int.cast_one, one_smul] at hL10
    exact L_ne_zero 1 hL10
  · push Not at hg0
    obtain ⟨m₀, hm₀⟩ := hg0
    obtain ⟨r₀, hr₀⟩ := exists_zero_of_isGG (isWeightZeroRotaBaxter_oddOp_iff.mp hRB).2.1
    have hP_mem0 : ∀ x : ModifiedWitt ℂ, P x ∈ grading ℂ 0 := fun x ↦ by
      rw [eq_sum x]
      simp only [P, Finsupp.sum, map_add, map_sum, map_smul, oddOp_L, Pi.zero_apply, zero_smul,
        smul_zero, Finset.sum_const_zero, zero_add, oddOp_G]
      exact sum_mem fun n _ ↦ Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (L_mem_zero (n + k)))
    have hP_zero : ∀ x ∈ grading ℂ 0, P x = 0 := fun x hx ↦ by
      rw [eq_sum x, mem_grading_zero_iff.mp hx, Finsupp.sum_zero_index, add_zero]
      simp only [Finsupp.sum, map_sum, map_smul, P, oddOp_L, Pi.zero_apply, zero_smul, smul_zero,
        Finset.sum_const_zero]
    let I₀ : Submodule ℂ (LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) :=
      (grading ℂ 0).comap (LinearMap.ofBilinLie _).toLinearMap
    let I₁ : Submodule ℂ (LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) :=
      (LinearMap.ker P).comap (LinearMap.ofBilinLie _).toLinearMap
    have hI₀_ideal : ∀ u ∈ I₀, ∀ v, ⁅u, v⁆ ∈ I₀ := by
      intro u hu v
      change ⁅P u.val, v.val⁆ - ⁅P v.val, u.val⁆ ∈ grading ℂ 0
      rw [hP_zero u.val hu, zero_lie, zero_sub, neg_mem_iff]
      simpa only [← lieSuperalgebra_bracket_eq, add_zero] using
        LieSuperalgebra.bracket_mem_grading (hP_mem0 v.val) (show u.val ∈ grading ℂ 0 from hu)
    have hG_not_I₀ :
        (⟨G ℂ 0⟩ : LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) ∉ I₀ := by
      intro hmem
      have hmem0 : G ℂ 0 ∈ grading ℂ 0 := hmem
      have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.oddPart 0)
        (Superalgebra.eq_zero_of_mem_of_mem_add_one (grading ℂ) hmem0 (G_mem_one 0))
      simp at hc
    have hG_not_I₁ :
        (⟨G ℂ (m₀ - k)⟩ : LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) ∉ I₁ := by
      intro hmem
      have hP : P (G ℂ (m₀ - k)) = 0 := hmem
      simp only [P, oddOp_G, sub_add_cancel] at hP
      have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.evenPart m₀) hP
      simp [hm₀] at hc
    have hJ₀ := comap_ideal_eq_grading_one hadm φ I₀ hI₀_ideal (u₀ := ⟨L ℂ 0⟩)
      (show (⟨L ℂ 0⟩ : LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) ∈ I₀ from
        L_mem_zero 0)
      (fun h ↦ L_ne_zero 0 (congrArg LinearMap.BilinLie.val h)) hG_not_I₀
    have hJ₁ := comap_ideal_eq_grading_one hadm φ I₁ (ker_bilinLie_isIdeal hRB hadm)
      (u₀ := ⟨G ℂ (r₀ - k)⟩) (by change P (G ℂ (r₀ - k)) = 0; simp [P, hr₀])
      (fun h ↦ G_ne_zero (r₀ - k) (congrArg LinearMap.BilinLie.val h)) hG_not_I₁
    have hmem1 :
        (⟨G ℂ (r₀ - k)⟩ : LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) ∈ I₁ := by
      change P (G ℂ (r₀ - k)) = 0; simp [P, hr₀]
    have hpre1 : φ.symm ⟨G ℂ (r₀ - k)⟩ ∈ I₁.comap φ.toLinearMap := by simpa using hmem1
    rw [hJ₁, ← hJ₀] at hpre1
    have hI₀_mem : G ℂ (r₀ - k) ∈ grading ℂ 0 := by
      rw [Submodule.mem_comap] at hpre1
      change φ (φ.symm ⟨G ℂ (r₀ - k)⟩) ∈ I₀ at hpre1
      rwa [φ.apply_symm_apply] at hpre1
    have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.oddPart (r₀ - k))
      (Superalgebra.eq_zero_of_mem_of_mem_add_one (grading ℂ) hI₀_mem (G_mem_one (r₀ - k)))
    simp at hc

/-- For every homogeneous odd weight-zero Rota--Baxter operator `oddOp k f g` over `ℂ`, the
commutator Lie algebra `BilinLie (commBracket (rbPreLieMul (oddOp k f g)))` is never isomorphic
to `ModifiedWitt ℂ`. -/
theorem not_exists_lieEquiv_bilinLie_rbPreLieMul_oddOp (k : ℤ) (f g : ℤ → ℂ)
    (hRB : IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g)) :
    let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _)
      (isLieAdmissible_rbPreLieMul hRB)
    let _ := LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self _)
      (isLieAdmissible_rbPreLieMul hRB)
    ¬ Nonempty (ModifiedWitt ℂ ≃ₗ⁅ℂ⁆
        LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul (oddOp (R := ℂ) k f g)))) := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact not_exists_lieEquiv_bilinLie_rbPreLieMul_gZero k f
  rcases eq_or_ne f 0 with rfl | hf
  · exact not_exists_lieEquiv_bilinLie_rbPreLieMul_fZero k g hRB
  let P : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ := oddOp (R := ℂ) k f g
  let hadm := isLieAdmissible_rbPreLieMul hRB
  let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _) hadm
  let _ := LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self _) hadm
  dsimp only
  rintro ⟨φ⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, g m₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hg (funext h0)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℤ, f n₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hf (funext h0)
  obtain ⟨r₀, hr₀⟩ := exists_zero_of_isGG (isWeightZeroRotaBaxter_oddOp_iff.mp hRB).2.1
  let I₁ : Submodule ℂ (LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) :=
    (LinearMap.ker P).comap (LinearMap.ofBilinLie _).toLinearMap
  let I₂ : Submodule ℂ (LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) :=
    ((grading ℂ 1).comap P).comap (LinearMap.ofBilinLie _).toLinearMap
  have hG_not_I₁ :
      (⟨G ℂ (m₀ - k)⟩ : LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) ∉ I₁ := by
    intro hmem
    have hP : P (G ℂ (m₀ - k)) = 0 := hmem
    simp only [P, oddOp_G, sub_add_cancel] at hP
    have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.evenPart m₀) hP
    simp [hm₀] at hc
  have hG_not_I₂ :
      (⟨G ℂ (m₀ - k)⟩ : LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P))) ∉ I₂ := by
    intro hmem
    have hP1 : P (G ℂ (m₀ - k)) ∈ grading ℂ 1 := hmem
    have hP0 : P (G ℂ (m₀ - k)) ∈ grading ℂ 0 := by
      simp only [P, oddOp_G, sub_add_cancel]
      exact Submodule.smul_mem _ _ (L_mem_zero m₀)
    have heq := Superalgebra.eq_zero_of_mem_of_mem_add_one (grading ℂ) hP0 hP1
    simp only [P, oddOp_G, sub_add_cancel] at heq
    have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.evenPart m₀) heq
    simp [hm₀] at hc
  have hJ₁ := comap_ideal_eq_grading_one hadm φ I₁ (ker_bilinLie_isIdeal hRB hadm)
    (u₀ := ⟨G ℂ (r₀ - k)⟩) (by change P (G ℂ (r₀ - k)) = 0; simp [P, hr₀])
    (fun h ↦ G_ne_zero (r₀ - k) (congrArg LinearMap.BilinLie.val h)) hG_not_I₁
  have hJ₂ := comap_ideal_eq_grading_one hadm φ I₂ (comap_grading_one_bilinLie_isIdeal hRB hadm)
    (u₀ := ⟨L ℂ 0⟩) (by
      change P (L ℂ 0) ∈ grading ℂ 1
      simp only [P, oddOp_L]
      exact Submodule.smul_mem _ _ (G_mem_one (0 + k)))
    (fun h ↦ L_ne_zero 0 (congrArg LinearMap.BilinLie.val h)) hG_not_I₂
  let u : LinearMap.BilinLie (LinearMap.commBracket (rbPreLieMul P)) := ⟨L ℂ (n₀ - k)⟩
  have hu_I₂ : u ∈ I₂ := by
    change P (L ℂ (n₀ - k)) ∈ grading ℂ 1
    simp only [P, oddOp_L, sub_add_cancel]
    exact Submodule.smul_mem _ _ (G_mem_one n₀)
  have hu_pre : φ.symm u ∈ I₂.comap φ.toLinearMap := by simpa using hu_I₂
  rw [hJ₂, ← hJ₁] at hu_pre
  have hu_I₁ : u ∈ I₁ := by simpa using hu_pre
  have hP0 : P (L ℂ (n₀ - k)) = 0 := hu_I₁
  simp only [P, oddOp_L, sub_add_cancel] at hP0
  have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.oddPart n₀) hP0
  simp [hn₀] at hc

/-- Graded super-commutator `x ▷ y - (-1)^{|x||y|} y ▷ x` induced by `rbPreLieMul P` via the
homogeneous projections `Superalgebra.proj (grading R)`. -/
noncomputable def superCommBracket {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  LinearMap.mk₂ R (fun x y ↦
      (rbPreLieMul P (Superalgebra.proj (grading R) 0 x) (Superalgebra.proj (grading R) 0 y) -
        Superalgebra.koszulSign 0 0 •
          rbPreLieMul P (Superalgebra.proj (grading R) 0 y) (Superalgebra.proj (grading R) 0 x)) +
      (rbPreLieMul P (Superalgebra.proj (grading R) 0 x) (Superalgebra.proj (grading R) 1 y) -
        Superalgebra.koszulSign 0 1 •
          rbPreLieMul P (Superalgebra.proj (grading R) 1 y) (Superalgebra.proj (grading R) 0 x)) +
      (rbPreLieMul P (Superalgebra.proj (grading R) 1 x) (Superalgebra.proj (grading R) 0 y) -
        Superalgebra.koszulSign 1 0 •
          rbPreLieMul P (Superalgebra.proj (grading R) 0 y) (Superalgebra.proj (grading R) 1 x)) +
      (rbPreLieMul P (Superalgebra.proj (grading R) 1 x) (Superalgebra.proj (grading R) 1 y) -
        Superalgebra.koszulSign 1 1 •
          rbPreLieMul P (Superalgebra.proj (grading R) 1 y) (Superalgebra.proj (grading R) 1 x)))
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]
      abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_comm _ (_ : R), smul_add])
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]
      abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_comm _ (_ : R), smul_add])

/-- Definitional unfolding of `superCommBracket P`. -/
theorem superCommBracket_def {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    superCommBracket P =
      LinearMap.mk₂ R (fun x y ↦
          (rbPreLieMul P (Superalgebra.proj (grading R) 0 x) (Superalgebra.proj (grading R) 0 y) -
            Superalgebra.koszulSign 0 0 •
              rbPreLieMul P (Superalgebra.proj (grading R) 0 y)
                (Superalgebra.proj (grading R) 0 x)) +
          (rbPreLieMul P (Superalgebra.proj (grading R) 0 x) (Superalgebra.proj (grading R) 1 y) -
            Superalgebra.koszulSign 0 1 •
              rbPreLieMul P (Superalgebra.proj (grading R) 1 y)
                (Superalgebra.proj (grading R) 0 x)) +
          (rbPreLieMul P (Superalgebra.proj (grading R) 1 x) (Superalgebra.proj (grading R) 0 y) -
            Superalgebra.koszulSign 1 0 •
              rbPreLieMul P (Superalgebra.proj (grading R) 0 y)
                (Superalgebra.proj (grading R) 1 x)) +
          (rbPreLieMul P (Superalgebra.proj (grading R) 1 x) (Superalgebra.proj (grading R) 1 y) -
            Superalgebra.koszulSign 1 1 •
              rbPreLieMul P (Superalgebra.proj (grading R) 1 y)
                (Superalgebra.proj (grading R) 1 x)))
        (fun _ _ _ ↦ by
          simp only [map_add, LinearMap.add_apply, smul_add]
          abel)
        (fun _ _ _ ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_comm _ (_ : R), smul_add])
        (fun _ _ _ ↦ by
          simp only [map_add, LinearMap.add_apply, smul_add]
          abel)
        (fun _ _ _ ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_comm _ (_ : R), smul_add]) :=
  rfl

/-- Evaluation of `superCommBracket P` on homogeneous elements `x ∈ grading R i` and
`y ∈ grading R j`. -/
theorem superCommBracket_apply_of_mem {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) {i j : ZMod 2} {x y : ModifiedWitt R}
    (hx : x ∈ grading R i) (hy : y ∈ grading R j) :
    superCommBracket P x y =
      rbPreLieMul P x y - Superalgebra.koszulSign i j • rbPreLieMul P y x := by
  have hx' : Superalgebra.proj (grading R) (i + 1) x = 0 :=
    Superalgebra.proj_of_mem_ne (grading R) hx
      (by rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;> decide)
  have hy' : Superalgebra.proj (grading R) (j + 1) y = 0 :=
    Superalgebra.proj_of_mem_ne (grading R) hy
      (by rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;> decide)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [superCommBracket_def, LinearMap.mk₂_apply]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all [Superalgebra.proj_of_mem_same (grading R) hx,
      Superalgebra.proj_of_mem_same (grading R) hy]

private lemma oddOp_gZero_of_mem_one {R : Type*} [CommRing R] (k : ℤ) (f : ℤ → R)
    {z : ModifiedWitt R} (hz : z ∈ grading R 1) : oddOp (R := R) k f 0 z = 0 := by
  rw [eq_sum z, mem_grading_one_iff.mp hz, Finsupp.sum_zero_index, zero_add]
  simp only [Finsupp.sum, map_sum, map_smul, oddOp_G, Pi.zero_apply, zero_smul, smul_zero,
    Finset.sum_const_zero]

private lemma superCommBracket_oddOp_gZero_eq_commBracket {R : Type*} [CommRing R]
    (k : ℤ) (f : ℤ → R) :
    superCommBracket (oddOp (R := R) k f 0) =
      LinearMap.commBracket (rbPreLieMul (oddOp (R := R) k f 0)) := by
  refine Superalgebra.bilinearMap_ext_of_mem (grading R) fun i j x hx y hy ↦ ?_
  rw [superCommBracket_apply_of_mem _ hx hy, LinearMap.commBracket_apply]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · simp
  · simp
  · simp
  · simp [rbPreLieMul_apply, oddOp_gZero_of_mem_one k f hx, oddOp_gZero_of_mem_one k f hy]

/-- No linear isomorphism `φ : ModifiedWitt ℂ ≃ₗ[ℂ] ModifiedWitt ℂ` intertwines the Lie
superbracket of `ModifiedWitt ℂ` with the graded super-commutator `superCommBracket (oddOp k f g)`
for any weight-zero Rota--Baxter operator `oddOp k f g`. -/
theorem not_exists_graded_commutator_iso_oddOp (k : ℤ) (f g : ℤ → ℂ)
    (hRB : IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g)) :
    ¬ ∃ φ : ModifiedWitt ℂ ≃ₗ[ℂ] ModifiedWitt ℂ,
      ∀ x y : ModifiedWitt ℂ,
        φ ⁅x, y⁆ = superCommBracket (oddOp (R := ℂ) k f g) (φ x) (φ y) := by
  rintro ⟨φ, hφ⟩
  rcases eq_or_ne g 0 with rfl | hg
  · let _ := LinearMap.BilinLie.lieRing (LinearMap.commBracket_self _)
      (isLieAdmissible_rbPreLieMul (isWeightZeroRotaBaxter_oddOp_gZero k f))
    let _ := LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self _)
      (isLieAdmissible_rbPreLieMul (isWeightZeroRotaBaxter_oddOp_gZero k f))
    let ψ := φ.trans
      (LinearMap.toBilinLie (LinearMap.commBracket (rbPreLieMul (oddOp (R := ℂ) k f 0))))
    refine not_exists_lieEquiv_bilinLie_rbPreLieMul_gZero k f ⟨{
      toFun := ψ
      map_add' := ψ.map_add
      map_smul' := ψ.map_smul
      map_lie' := fun {x y} ↦ LinearMap.BilinLie.ext ?_
      invFun := ψ.symm
      left_inv := ψ.left_inv
      right_inv := ψ.right_inv
    }⟩
    change φ ⁅x, y⁆ = LinearMap.commBracket (rbPreLieMul (oddOp k f 0)) (φ x) (φ y)
    rw [hφ x y, superCommBracket_oddOp_gZero_eq_commBracket k f]
  · let P : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ := oddOp (R := ℂ) k f g
    have hskew : ∀ u v : ModifiedWitt ℂ, superCommBracket P u v = -superCommBracket P v u := by
      intro u v
      have h := hφ (φ.symm u) (φ.symm v)
      have h' := hφ (φ.symm v) (φ.symm u)
      simp only [φ.apply_symm_apply] at h h'
      rw [← h, ← h', ← lie_skew (φ.symm v) (φ.symm u), map_neg, neg_neg]
    have hGG_zero : ∀ r s : ℤ,
        rbPreLieMul P (G ℂ (r - k)) (G ℂ (s - k)) +
          rbPreLieMul P (G ℂ (s - k)) (G ℂ (r - k)) = 0 := by
      intro r s
      have heq : superCommBracket P (G ℂ (r - k)) (G ℂ (s - k)) =
          rbPreLieMul P (G ℂ (r - k)) (G ℂ (s - k)) +
            rbPreLieMul P (G ℂ (s - k)) (G ℂ (r - k)) := by
        rw [superCommBracket_apply_of_mem P (G_mem_one (r - k)) (G_mem_one (s - k)),
          Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]
      have hsym : superCommBracket P (G ℂ (r - k)) (G ℂ (s - k)) =
          superCommBracket P (G ℂ (s - k)) (G ℂ (r - k)) := by
        rw [heq, superCommBracket_apply_of_mem P (G_mem_one (s - k)) (G_mem_one (r - k)),
          Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, add_comm]
      have hneg := hskew (G ℂ (r - k)) (G ℂ (s - k))
      rw [← hsym] at hneg
      have h2 : (2 : ℂ) • superCommBracket P (G ℂ (r - k)) (G ℂ (s - k)) = 0 := by
        rw [two_smul]
        nth_rw 2 [hneg]
        exact add_neg_cancel _
      have h0 : superCommBracket P (G ℂ (r - k)) (G ℂ (s - k)) = 0 :=
        (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rwa [← heq]
    have hcoeff (r s : ℤ) :
        ((r - s + k - 1 : ℤ) : ℂ) * g r + ((s - r + k - 1 : ℤ) : ℂ) * g s = 0 := by
      have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.oddPart (r + s - k)) (hGG_zero r s)
      simp only [P, add_oddPart, rbPreLieMul_oddOp_G_G, smul_oddPart, G_oddPart,
        Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        sub_add_cancel, show r - (s - k) - 1 = r - s + k - 1 by omega,
        show s - (r - k) - 1 = s - r + k - 1 by omega,
        show r - k + (s - k) + k = r + s - k by omega,
        show s - k + (r - k) + k = r + s - k by omega,
        Finsupp.single_eq_same, mul_one, zero_oddPart, Finsupp.coe_zero, Pi.zero_apply] at hc
      exact hc
    by_cases hk1 : k = 1
    · subst hk1
      have hconst : ∀ r : ℤ, g r = g 0 := by
        intro r
        by_cases hr0 : r = 0
        · rw [hr0]
        · have hc := hcoeff r 0
          rw [show r - 0 + 1 - 1 = r by omega, show (0 : ℤ) - r + 1 - 1 = -r by omega] at hc
          have hmul : (r : ℂ) * (g r - g 0) = 0 := by
            push_cast at hc
            linear_combination hc
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr hr0))
      have hgg := (isWeightZeroRotaBaxter_oddOp_iff.mp hRB).2.1 1 0
      rw [add_zero, sub_zero, hconst 1] at hgg
      simp only [Int.cast_one, one_mul, add_sub_cancel_right, sub_self, zero_add] at hgg
      have hsq : g 0 * g 0 = 0 := by linear_combination -hgg
      have hg0 : g 0 = 0 := mul_self_eq_zero.mp hsq
      exact hg (funext fun r ↦ (hconst r).trans hg0)
    · refine hg (funext fun r ↦ ?_)
      have hc := hcoeff r r
      rw [sub_self, zero_add] at hc
      have hmul : (2 * ((k - 1 : ℤ) : ℂ)) * g r = 0 := by
        calc (2 * ((k - 1 : ℤ) : ℂ)) * g r
            = ((k - 1 : ℤ) : ℂ) * g r + ((k - 1 : ℤ) : ℂ) * g r := by ring
          _ = 0 := hc
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (by omega)))

end PreLieNonIsomorphism

section ClassicalYangBaxter

open PaperLib

/-- Finite-support formal $r$-matrix `∑ n ∈ s, g (n + k) • (L R (n + k) ⊗ₜ G R n)` in
`ModifiedWitt R ⊗[R] ModifiedWitt R`. -/
noncomputable def rbRMatrixFin {R : Type*} [CommRing R] (k : ℤ) (g : ℤ → R)
    (s : Finset ℤ) : ModifiedWitt R ⊗[R] ModifiedWitt R :=
  ∑ n ∈ s, g (n + k) • (L R (n + k) ⊗ₜ[R] G R n)

/-- Definitional unfolding of `rbRMatrixFin`. -/
theorem rbRMatrixFin_def {R : Type*} [CommRing R] (k : ℤ) (g : ℤ → R) (s : Finset ℤ) :
    rbRMatrixFin k g s = ∑ n ∈ s, g (n + k) • (L R (n + k) ⊗ₜ[R] G R n) := rfl

/-- When `k = 1`, `g m = if m = 0 then c else 0`, and `-1 ∈ s`, `rbRMatrixFin k g s` evaluates to
`c • (L R 0 ⊗ₜ[R] G R (-1))`. -/
theorem rbRMatrixFin_one_deltaZero {R : Type*} [CommRing R] (c : R) (s : Finset ℤ)
    (hs : (-1 : ℤ) ∈ s) :
    rbRMatrixFin 1 (fun m ↦ if m = 0 then c else 0) s = c • (L R 0 ⊗ₜ[R] G R (-1)) := by
  rw [rbRMatrixFin_def, Finset.sum_eq_single (-1)]
  · simp
  · intro n _ hn
    rw [ite_eq_right (fun h : n + 1 = 0 ↦ hn (by omega)), zero_smul]
  · intro h
    exact absurd hs h

/-- Whenever `c ≠ 0` and `-1 ∈ s`, `rbRMatrixFin 1 (fun m ↦ if m = 0 then c else 0) s` is
nonzero. -/
theorem rbRMatrixFin_one_deltaZero_ne_zero {R : Type*} [CommRing R] {c : R} (hc : c ≠ 0)
    (s : Finset ℤ) (hs : (-1 : ℤ) ∈ s) :
    rbRMatrixFin 1 (fun m ↦ if m = 0 then c else 0) s ≠ 0 := by
  intro h0
  rw [rbRMatrixFin_one_deltaZero c s hs] at h0
  let α : Module.Dual R (ModifiedWitt R) :=
    { toFun := fun x ↦ x.evenPart 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let β : Module.Dual R (ModifiedWitt R) :=
    { toFun := fun x ↦ x.oddPart (-1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev := congrArg (LieAlgebra.pairDualEval α β) h0
  have hα : α (L R 0) = 1 := by change (L R 0).evenPart 0 = 1; simp
  have hβ : β (G R (-1)) = 1 := by change (G R (-1)).oddPart (-1) = 1; simp
  simp only [map_smul, LieAlgebra.pairDualEval_tmul, map_zero, smul_eq_mul, hα, hβ,
    mul_one] at hev
  exact hc hev

/-- Every pure tensor `c • (L R (n + 1) ⊗ₜ[R] G R n)` satisfies the classical Yang--Baxter
equation in `ModifiedWitt R`. -/
theorem satisfiesCYBE_c_smul_L_succ_tmul_G {R : Type*} [CommRing R] (c : R) (n : ℤ) :
    LieAlgebra.SatisfiesCYBE (c • (L R (n + 1) ⊗ₜ[R] G R n)) := by
  refine LieAlgebra.SatisfiesCYBE.smul c ?_
  rw [LieAlgebra.satisfiesCYBE_iff, LieAlgebra.cybeTensor_tmul, lie_G_L]
  simp

/-- Specialization `c • (L R 1 ⊗ₜ[R] G R 0)` satisfies the classical Yang--Baxter equation. -/
theorem satisfiesCYBE_one_zero {R : Type*} [CommRing R] (c : R) :
    LieAlgebra.SatisfiesCYBE (c • (L R 1 ⊗ₜ[R] G R 0)) :=
  satisfiesCYBE_c_smul_L_succ_tmul_G c 0

/-- Specialization `c • (L R 0 ⊗ₜ[R] G R (-1))` satisfies the classical Yang--Baxter equation. -/
theorem satisfiesCYBE_zero_neg_one {R : Type*} [CommRing R] (c : R) :
    LieAlgebra.SatisfiesCYBE (c • (L R 0 ⊗ₜ[R] G R (-1))) := by
  simpa using satisfiesCYBE_c_smul_L_succ_tmul_G c (-1)

end ClassicalYangBaxter

end ModifiedWitt

end Papers.arxiv_2512_04294
