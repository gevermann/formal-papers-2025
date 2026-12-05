module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Adaricheva, A. Mata, S. Silberger, A.
   Zamojska-Dzienio, "Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and
   Beyond", arXiv:2507.22682 (v3), https://arxiv.org/abs/2507.22682, DOI:
   https://doi.org/10.46298/dmtcs.16374. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2507_22682.ConvexGeometryCdimTwo
public import Papers.arxiv_2507_22682.Semidistributive
public import Papers.arxiv_2507_22682.GeneralObservations
public import Papers.arxiv_2507_22682.JoinSemidistributive
public import PaperLib.Order.FreeLattice.Doubling

import PaperLib.Order.FreeLattice.FinitelyPresented
import Mathlib.Tactic.FinCases

/-!
# Interval Doubling, Example 6.3, and Disproof Witnesses

Formalization of Figures 4 and 11, Example 6.2 / Table 1, and counterexample witnesses from
`arXiv:2507.22682v3`:

1. **Figure 4**: Bounded interval doubling `IntervalDoubling (Fin 3 × Fin 2) (1, 0) (2, 0)` whose
   maximal sublattice complement `[a, c]` contains two join-irreducibles `a, a'` where `a'` has
   no lower cover in `M`.
2. **Example 6.2 / Figure 11 / Table 1**: 10-element `cdim = 2` convex geometry `ex63Perm` with
   trivial chain intersection and all 9 maximal-sublattice complements verified via
   `cdimTwoComplementsExec`.
3. **`B_3` `coat` witness & compiling disproofs**: `Fin 3 → Bool` witness explaining why
   `isInterval_complSet_of_isCoatom` uses a direct proof avoiding `m_star < c`, plus compiling
   counterexamples to the seven literal source discrepancies recorded in
   `README.md#formalization-notes`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_22682

open ClosureOperator

/-! ### 3. Figure 4: Bounded Interval Doubling Counterexample to Hypothesis 4 -/

section Figure4

/-- The bounded interval-doubled lattice of Figure 4: `(Fin 3 × Fin 2)[(1, 0), (2, 0)]`. -/
abbrev fig4Lattice : Type := Lattice.IntervalDoubling (Fin 3 × Fin 2) (1, 0) (2, 0)

private lemma mem_Icc_fig4_10 : ((1 : Fin 3), (0 : Fin 2)) ∈ Set.Icc ((1, 0) : Fin 3 × Fin 2)
    (2, 0) := ⟨le_rfl, by decide⟩

private lemma mem_Icc_fig4_20 : ((2 : Fin 3), (0 : Fin 2)) ∈ Set.Icc ((1, 0) : Fin 3 × Fin 2)
    (2, 0) := ⟨by decide, le_rfl⟩

private lemma not_mem_Icc_fig4_11 :
    ((1 : Fin 3), (1 : Fin 2)) ∉ Set.Icc ((1, 0) : Fin 3 × Fin 2) (2, 0) := by decide

private lemma not_mem_Icc_fig4_01 :
    ((0 : Fin 3), (1 : Fin 2)) ∉ Set.Icc ((1, 0) : Fin 3 × Fin 2) (2, 0) := by decide

/-- Element `a = inIcc (1, 0) false` of `fig4Lattice`. -/
def fig4A : fig4Lattice := Lattice.IntervalDoubling.inIcc (1, 0) mem_Icc_fig4_10 false

/-- Element `a' = inIcc (1, 0) true` of `fig4Lattice`. -/
def fig4A' : fig4Lattice := Lattice.IntervalDoubling.inIcc (1, 0) mem_Icc_fig4_10 true

/-- Element `c = outside (1, 1)` of `fig4Lattice`. -/
def fig4C : fig4Lattice := Lattice.IntervalDoubling.outside (1, 1) not_mem_Icc_fig4_11

private def fig4B : fig4Lattice := Lattice.IntervalDoubling.inIcc (2, 0) mem_Icc_fig4_20 false
private def fig4B' : fig4Lattice := Lattice.IntervalDoubling.inIcc (2, 0) mem_Icc_fig4_20 true
private def fig4U : fig4Lattice := Lattice.IntervalDoubling.outside (0, 1) not_mem_Icc_fig4_01

/-- `fig4Lattice` is a bounded lattice (in the sense of Alan Day / McKenzie). -/
theorem isBoundedLattice_fig4Lattice : Lattice.IsBoundedLattice fig4Lattice :=
  (Lattice.IntervalDoubling.isBoundedLattice_iff (1, 0) (2, 0)).mpr
    PaperLib.Lattice.isBoundedLattice_of_finite_distrib

private lemma fig4_val_eq_one_iff (p : fig4Lattice) :
    p.val.1 = 1 ↔ p = fig4A ∨ p = fig4A' ∨ p = fig4C := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> rfl⟩
  cases p with
  | outside x hx =>
    rcases x with ⟨x1, x2⟩; dsimp at h; subst h; fin_cases x2
    · exact absurd (by decide) hx
    · exact Or.inr (Or.inr rfl)
  | inIcc x hx j =>
    rcases x with ⟨x1, x2⟩; dsimp at h; subst h; fin_cases x2
    · cases j <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    · exact absurd hx (by decide)

private lemma mem_Icc_fig4A_fig4C_iff_val (p : fig4Lattice) :
    p ∈ Set.Icc fig4A fig4C ↔ p.val.1 = 1 := by
  refine ⟨fun ⟨hpA, hpC⟩ ↦ le_antisymm (Lattice.IntervalDoubling.val_le_val_of_le hpC).1
      (Lattice.IntervalDoubling.val_le_val_of_le hpA).1, fun h ↦ ?_⟩
  rcases (fig4_val_eq_one_iff p).mp h with rfl | rfl | rfl
  · exact ⟨le_rfl, by simp [fig4A, fig4C]⟩
  · exact ⟨by simp [fig4A, fig4A'], by simp [fig4A', fig4C]⟩
  · exact ⟨by simp [fig4A, fig4C], le_rfl⟩

private lemma mem_Icc_fig4A_fig4C_iff (p : fig4Lattice) :
    p ∈ Set.Icc fig4A fig4C ↔ p = fig4A ∨ p = fig4A' ∨ p = fig4C :=
  (mem_Icc_fig4A_fig4C_iff_val p).trans (fig4_val_eq_one_iff p)

/-- The maximal sublattice `(Set.Icc fig4A fig4C)ᶜ` of `fig4Lattice`. -/
noncomputable def fig4MaxSublattice : Sublattice fig4Lattice :=
  Sublattice.ofIsSublattice (Set.Icc fig4A fig4C)ᶜ
    ⟨fun p hp q hq hsup ↦ by
      rw [Set.mem_compl_iff, mem_Icc_fig4A_fig4C_iff_val] at hp hq
      rw [mem_Icc_fig4A_fig4C_iff_val] at hsup
      have hfst : p.val.1 ⊔ q.val.1 = 1 := by
        rw [← Lattice.IntervalDoubling.proj_apply, ← Lattice.IntervalDoubling.proj_apply,
          ← Prod.fst_sup, ← map_sup Lattice.IntervalDoubling.proj p q]
        exact hsup
      generalize p.val.1 = a at *; generalize q.val.1 = b at *
      fin_cases a <;> fin_cases b <;> simp_all,
    fun p hp q hq hinf ↦ by
      rw [Set.mem_compl_iff, mem_Icc_fig4A_fig4C_iff_val] at hp hq
      rw [mem_Icc_fig4A_fig4C_iff_val] at hinf
      have hfst : p.val.1 ⊓ q.val.1 = 1 := by
        rw [← Lattice.IntervalDoubling.proj_apply, ← Lattice.IntervalDoubling.proj_apply,
          ← Prod.fst_inf, ← map_inf Lattice.IntervalDoubling.proj p q]
        exact hinf
      generalize p.val.1 = a at *; generalize q.val.1 = b at *
      fin_cases a <;> fin_cases b <;> simp_all⟩

@[simp] theorem complSet_fig4MaxSublattice :
    complSet fig4MaxSublattice = Set.Icc fig4A fig4C := by
  rw [complSet_def]; exact compl_compl _

theorem complSet_fig4MaxSublattice_eq_triple :
    complSet fig4MaxSublattice = {fig4A, fig4A', fig4C} := by
  rw [complSet_fig4MaxSublattice]; ext p; exact mem_Icc_fig4A_fig4C_iff p

private lemma fig4_eq_of_val_outside {p : fig4Lattice} {x : Fin 3 × Fin 2}
    (hx : x ∉ Set.Icc ((1, 0) : Fin 3 × Fin 2) (2, 0)) (hp : p.val = x) :
    p = Lattice.IntervalDoubling.outside x hx := by
  cases p with
  | outside y hy => simp only [Lattice.IntervalDoubling.val_outside] at hp; subst hp; rfl
  | inIcc y hy j =>
    simp only [Lattice.IntervalDoubling.val_inIcc] at hp; exact absurd (hp ▸ hy) hx

private lemma fig4_eq_inIcc_10_of_val {p : fig4Lattice} (hp : p.val = (1, 0)) :
    p = fig4A ∨ p = fig4A' := by
  rcases (fig4_val_eq_one_iff p).mp (congrArg Prod.fst hp) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (congrArg Prod.snd hp) (by decide)

/-- `fig4MaxSublattice` is a maximal sublattice of `fig4Lattice`. -/
theorem isMaximalSublattice_fig4MaxSublattice : IsMaximalSublattice fig4MaxSublattice := by
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ ?_, fun T hMT ↦ Sublattice.coe_eq_univ.mp <|
      Set.eq_univ_iff_forall.mpr fun p ↦ ?_⟩
  · exact (htop ▸ Sublattice.mem_top fig4A : fig4A ∈ fig4MaxSublattice) (by simp [fig4A, fig4C])
  · obtain ⟨t, htT, htM⟩ := Set.not_subset.mp hMT.not_ge
    have hmem_of_ne1 {q : fig4Lattice} (hq : q.val.1 ≠ 1) : q ∈ T :=
      hMT.le fun h ↦ hq ((mem_Icc_fig4A_fig4C_iff_val q).mp h)
    have hB : fig4B ∈ T := hmem_of_ne1 (by decide)
    have hB' : fig4B' ∈ T := hmem_of_ne1 (by decide)
    have hU : fig4U ∈ T := hmem_of_ne1 (by decide)
    have hAU : fig4A ⊔ fig4U = fig4C := fig4_eq_of_val_outside not_mem_Icc_fig4_11 <| by
      rw [← Lattice.IntervalDoubling.proj_apply, map_sup]; decide
    have hA'U : fig4A' ⊔ fig4U = fig4C := fig4_eq_of_val_outside not_mem_Icc_fig4_11 <| by
      rw [← Lattice.IntervalDoubling.proj_apply, map_sup]; decide
    have hCB : fig4C ⊓ fig4B = fig4A := by
      have hval : (fig4C ⊓ fig4B).val = (1, 0) := by
        rw [← Lattice.IntervalDoubling.proj_apply, map_inf]; decide
      refine (fig4_eq_inIcc_10_of_val hval).resolve_right fun heq ↦ ?_
      have hle : fig4A' ≤ fig4B := heq ▸ inf_le_right
      exact absurd (by simpa [fig4A', fig4B] using hle.2) (by decide)
    have hCB' : fig4C ⊓ fig4B' = fig4A' := by
      have hval : (fig4C ⊓ fig4B').val = (1, 0) := by
        rw [← Lattice.IntervalDoubling.proj_apply, map_inf]; decide
      refine (fig4_eq_inIcc_10_of_val hval).resolve_left fun heq ↦ ?_
      have hle : fig4A' ≤ fig4A :=
        heq ▸ le_inf (by simp [fig4A', fig4C]) (by simp [fig4A', fig4B'])
      exact absurd (by simpa [fig4A', fig4A] using hle.2) (by decide)
    have hC : fig4C ∈ T := by
      rcases (mem_Icc_fig4A_fig4C_iff t).mp (not_not.mp htM) with rfl | rfl | rfl
      · exact hAU ▸ T.sup_mem htT hU
      · exact hA'U ▸ T.sup_mem htT hU
      · exact htT
    have hA : fig4A ∈ T := hCB ▸ T.inf_mem hC hB
    have hA' : fig4A' ∈ T := hCB' ▸ T.inf_mem hC hB'
    by_cases hp : p ∈ fig4MaxSublattice
    · exact hMT.le hp
    · rcases (mem_Icc_fig4A_fig4C_iff p).mp (not_not.mp hp) with rfl | rfl | rfl <;> assumption

/-- `fig4A` is join-irreducible in `fig4Lattice`. -/
theorem supIrred_fig4A : SupIrred fig4A := by
  have h10 : SupIrred ((1 : Fin 3), (0 : Fin 2)) :=
    ⟨fun hmin ↦ absurd (hmin (show ((0 : Fin 3), (0 : Fin 2)) ≤ (1, 0) by decide)) (by decide),
     fun {u v} huv ↦ by
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;> simp_all⟩
  have hlift : Lattice.IntervalDoubling.liftFalse (a := ((1 : Fin 3), (0 : Fin 2)))
      (b := ((2 : Fin 3), (0 : Fin 2))) ((1 : Fin 3), (0 : Fin 2)) = fig4A := by
    have hle : Lattice.IntervalDoubling.liftFalse (a := ((1 : Fin 3), (0 : Fin 2)))
        (b := ((2 : Fin 3), (0 : Fin 2))) ((1 : Fin 3), (0 : Fin 2)) ≤ fig4A :=
      Lattice.IntervalDoubling.liftFalse_le_iff.mpr le_rfl
    refine (fig4_eq_inIcc_10_of_val (Lattice.IntervalDoubling.val_liftFalse _)).resolve_right
      fun heq ↦ ?_
    rw [heq, fig4A', fig4A, Lattice.IntervalDoubling.inIcc_le_inIcc] at hle
    exact absurd hle.2 (by decide)
  exact hlift ▸ Lattice.IntervalDoubling.supIrred_liftFalse_iff.mpr h10

/-- `fig4A'` is also join-irreducible in `fig4Lattice`. -/
theorem supIrred_fig4A' : SupIrred fig4A' := by
  refine ⟨fun hmin ↦ ?_, fun {u v} huv ↦ ?_⟩
  · have hle := hmin (show fig4A ≤ fig4A' by simp [fig4A, fig4A'])
    simp only [fig4A, fig4A', Lattice.IntervalDoubling.inIcc_le_inIcc] at hle
    exact absurd hle.2 (by decide)
  · have hlt_imp (w : fig4Lattice) (hw : w ≤ fig4A') : w = fig4A' ∨ w ≤ fig4A := by
      have hval : w.val ≤ (1, 0) := Lattice.IntervalDoubling.val_le_val_of_le hw
      cases w with
      | outside x hx => right; simpa [fig4A] using hval
      | inIcc x hx j =>
        have hxeq : x = (1, 0) := le_antisymm hval hx.1
        subst hxeq; cases j <;> [exact Or.inr (by simp [fig4A]); exact Or.inl rfl]
    rcases hlt_imp u (huv ▸ le_sup_left) with rfl | huA
    · exact Or.inl rfl
    · rcases hlt_imp v (huv ▸ le_sup_right) with rfl | hvA
      · exact Or.inr rfl
      · exfalso; have hle : fig4A' ≤ fig4A := huv ▸ sup_le huA hvA
        simp only [fig4A, fig4A', Lattice.IntervalDoubling.inIcc_le_inIcc] at hle
        exact absurd hle.2 (by decide)

/-- In `fig4Lattice`, `fig4A' ∈ complSet fig4MaxSublattice` has no lower cover in
`fig4MaxSublattice`. -/
theorem not_exists_covBy_fig4A' : ¬ ∃ m ∈ fig4MaxSublattice, m ⋖ fig4A' := by
  rintro ⟨m, hmM, hcov⟩
  have hm_le : m ≤ fig4A := by
    have hval : m.val ≤ (1, 0) := Lattice.IntervalDoubling.val_le_val_of_le hcov.le
    cases m with
    | outside x hx => simpa [fig4A] using hval
    | inIcc x hx j =>
      have hxeq : x = (1, 0) := le_antisymm hval hx.1
      subst hxeq; cases j
      · exact le_rfl
      · exact absurd ((mem_Icc_fig4A_fig4C_iff_val _).mpr rfl) hmM
  have hm_lt : m < fig4A := lt_of_le_of_ne hm_le fun h ↦
    hmM (h ▸ (mem_Icc_fig4A_fig4C_iff_val fig4A).mpr rfl)
  have hA_lt : fig4A < fig4A' := lt_of_le_not_ge (by simp [fig4A, fig4A']) fun hle ↦ by
    simp only [fig4A, fig4A', Lattice.IntervalDoubling.inIcc_le_inIcc] at hle
    exact absurd hle.2 (by decide)
  exact hcov.2 hm_lt hA_lt

end Figure4

/-! ### 4. Example 6.2 / Figure 11 / Table 1 -/

section Example63

/-- Explicit forward permutation `[2, 5, 6, 9, 0, 7, 8, 4, 1, 3]` on `Fin 10` for Example 6.2. -/
@[expose] def ex63Vec : Fin 10 → Fin 10 := ![2, 5, 6, 9, 0, 7, 8, 4, 1, 3]

/-- Explicit inverse permutation `[4, 8, 0, 9, 7, 1, 2, 5, 6, 3]` on `Fin 10` for Example 6.2. -/
@[expose] def ex63InvVec : Fin 10 → Fin 10 := ![4, 8, 0, 9, 7, 1, 2, 5, 6, 3]

/-- Generating permutation `ex63Perm : Equiv.Perm (Fin 10)` of Example 6.2 / Figure 11. -/
@[expose] def ex63Perm : Equiv.Perm (Fin 10) where
  toFun := ex63Vec
  invFun := ex63InvVec
  left_inv := by decide
  right_inv := by decide

/-- The two generating chains of Example 6.2 have trivial chain intersection. -/
theorem ex63Perm_hasTrivialChainIntersection :
    HasTrivialChainIntersection (permChains ex63Perm) := by
  rw [hasTrivialChainIntersection_iff]; intro S hS0 hS1
  by_cases hemp : S = ∅
  · exact Or.inl hemp
  · right
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have h0 : (0 : Fin 10) ∈ S :=
      hS0 hx ((permChains_zero_le_iff ex63Perm 0 x).mpr (Fin.zero_le x))
    have h9 : (9 : Fin 10) ∈ S := hS1 h0 (by rw [permChains_one_le_iff]; decide)
    exact Set.eq_univ_iff_forall.mpr fun z ↦
      hS0 h9 ((permChains_zero_le_iff ex63Perm z 9).mpr (Fin.le_last z))

/-- The 9 symbolic descriptors output by Algorithm 6.8 on `ex63Perm`. -/
@[expose] def ex63ExpectedDescs : List (ComplDesc 10) :=
  [.single 0 1, .single 0 3, .single 0 4, .single 1 4, .single 0 5, .union 7,
   .single 0 8, .single 1 8, .single 1 9]

/-- Verified fast execution of `cdimTwoComplementsExec` on `ex63Perm`. -/
theorem ex63Perm_exec_eq : (cdimTwoComplementsExec ex63Perm).1 = ex63ExpectedDescs := rfl

/-- Complete classification of all 9 maximal-sublattice complements of `permClosure ex63Perm`. -/
theorem ex63Perm_complements_iff (S : Set (permClosure ex63Perm).Closeds) :
    (∃ M : Sublattice (permClosure ex63Perm).Closeds, IsMaximalSublattice M ∧ complSet M = S) ↔
      S ∈ ex63ExpectedDescs.map (evalComplDesc ex63Perm) := by
  rw [← mem_cdimTwoComplementsAlg_iff (by simp) ex63Perm_hasTrivialChainIntersection S,
    ← cdimTwoComplementsExec_map_eval ex63Perm, ex63Perm_exec_eq]

/-- `cdimTwoComplementsAlg ex63Perm` outputs exactly 9 distinct complement sets. -/
theorem ex63Perm_complements_card : (cdimTwoComplementsAlg ex63Perm).length = 9 := by
  rw [← cdimTwoComplementsExec_map_eval ex63Perm, List.length_map, ex63Perm_exec_eq]; rfl

end Example63

/-! ### 5. `B_3` `coat` Witness and Counterexamples to Source Discrepancies -/

section CoatWitnessAndErrata

/-- Sublattice `{⊥, {1}, {2}, {0, 2}, {1, 2}, ⊤}` of `B_3 = Fin 3 → Bool`, equal to
`[{0}, {0, 1}]ᶜ`. -/
noncomputable def b3CoatSublattice : Sublattice (Fin 3 → Bool) :=
  Sublattice.ofIsSublattice {f : Fin 3 → Bool | f 0 = false ∨ f 2 = true}
    ⟨fun _ hx _ hy ↦ hx.elim (fun h ↦ hy.elim (fun h' ↦ Or.inl (by simp [h, h']))
      (fun h' ↦ Or.inr (by simp [h']))) (fun h ↦ Or.inr (by simp [h])),
     fun _ hx _ hy ↦ hx.elim (fun h ↦ Or.inl (by simp [h])) fun h ↦
      hy.elim (fun h' ↦ Or.inl (by simp [h'])) (fun h' ↦ Or.inr (by simp [h, h']))⟩

/-- The coatom `{0, 1}` in `Fin 3 → Bool`. -/
def b3CoatElem : Fin 3 → Bool := ![true, true, false]

theorem isMaximalSublattice_b3CoatSublattice : IsMaximalSublattice b3CoatSublattice := by
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ ?_, fun T hMT ↦ Sublattice.coe_eq_univ.mp <|
      Set.eq_univ_iff_forall.mpr fun f ↦ ?_⟩
  · rcases (htop ▸ Sublattice.mem_top b3CoatElem : b3CoatElem ∈ b3CoatSublattice) with h0 | h2 <;>
      simp [b3CoatElem] at *
  · obtain ⟨t, htT, htM⟩ := Set.not_subset.mp hMT.not_ge
    have ht0 : t 0 = true := Bool.eq_true_of_not_eq_false fun h ↦ htM (Or.inl h)
    have ht2 : t 2 = false := Bool.eq_false_of_not_eq_true fun h ↦ htM (Or.inr h)
    have h1 : (![false, true, false] : Fin 3 → Bool) ∈ T := hMT.le (Or.inl rfl)
    have h02 : (![true, false, true] : Fin 3 → Bool) ∈ T := hMT.le (Or.inr rfl)
    have h_a0 : (![true, false, false] : Fin 3 → Bool) ∈ T :=
      (show t ⊓ ![true, false, true] = ![true, false, false] by
        ext i; fin_cases i <;> simp [ht0, ht2]) ▸ T.inf_mem htT h02
    have h_c01 : b3CoatElem ∈ T :=
      (show (![true, false, false] : Fin 3 → Bool) ⊔ ![false, true, false] = b3CoatElem by
        ext i; fin_cases i <;> rfl) ▸ T.sup_mem h_a0 h1
    by_cases hfM : f ∈ b3CoatSublattice
    · exact hMT.le hfM
    · have hf0 : f 0 = true := Bool.eq_true_of_not_eq_false fun h ↦ hfM (Or.inl h)
      have hf2 : f 2 = false := Bool.eq_false_of_not_eq_true fun h ↦ hfM (Or.inr h)
      cases h1' : f 1
      · exact (show f = ![true, false, false] by
          ext i; fin_cases i <;> simp [hf0, h1', hf2]) ▸ h_a0
      · exact (show f = b3CoatElem by
          ext i; fin_cases i <;> simp [b3CoatElem, hf0, h1', hf2]) ▸ h_c01

theorem isCoatom_b3CoatElem : IsCoatom b3CoatElem := by
  refine ⟨fun htop ↦ by have h2 := congrFun htop 2; simp [b3CoatElem] at h2, fun f hf ↦ ?_⟩
  have hf2 : f 2 = true := Bool.eq_true_of_not_eq_false fun h2 ↦ hf.ne <| by
    ext i; fin_cases i
    · exact le_antisymm (hf.le 0) (Bool.le_true _)
    · exact le_antisymm (hf.le 1) (Bool.le_true _)
    · exact h2.symm
  ext i; fin_cases i
  · exact le_antisymm (Bool.le_true _) (hf.le 0)
  · exact le_antisymm (Bool.le_true _) (hf.le 1)
  · exact hf2

theorem b3CoatElem_mem_complSet : b3CoatElem ∈ complSet b3CoatSublattice := by
  rw [mem_complSet_iff]; rintro (h0 | h2) <;> simp [b3CoatElem] at *

/-- In `B_3 = Fin 3 → Bool`, `b3CoatSublattice` has no maximal element of `M \ {⊤}` below the
coatom `b3CoatElem ∈ complSet M`, explaining why `isInterval_complSet_of_isCoatom` cannot pass
through `gist` via `m_star < c`. -/
theorem b3Coat_no_maximal_lt :
    ∀ m_star : Fin 3 → Bool,
      Maximal (fun x ↦ x ∈ b3CoatSublattice ∧ x ≠ ⊤) m_star → ¬ m_star < b3CoatElem := by
  intro m_star ⟨⟨hmM, _⟩, hm_max⟩ hlt
  have hm2 : m_star 2 = false :=
    Bool.eq_false_of_le_false (by simpa [b3CoatElem] using hlt.le 2)
  have hm0 : m_star 0 = false := hmM.resolve_right (by simp [hm2])
  let u : Fin 3 → Bool := ![false, true, true]
  have hu_top : u ≠ ⊤ := fun h ↦ by have h0 := congrFun h 0; simp [u] at h0
  have hm_le_u : m_star ≤ u := fun i ↦ by fin_cases i <;> simp [hm0, hm2, u]
  have h2 : true ≤ false := by simpa [u, hm2] using hm_max ⟨Or.inr rfl, hu_top⟩ hm_le_u 2
  exact absurd h2 (by decide)

/-- Proper maximal sublattice `{false}` of `Bool` (`⊤ ∉ M`). -/
noncomputable def boolBotSublattice : Sublattice Bool :=
  Sublattice.ofIsSublattice {false} ⟨by simp, by simp⟩

/-- Proper maximal sublattice `{true}` of `Bool` (`⊥ ∉ M`). -/
noncomputable def boolTopSublattice : Sublattice Bool :=
  Sublattice.ofIsSublattice {true} ⟨by simp, by simp⟩

theorem isMaximalSublattice_boolBotSublattice : IsMaximalSublattice boolBotSublattice := by
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ absurd (htop ▸ Sublattice.mem_top true : true ∈ boolBotSublattice)
      (by simp [boolBotSublattice]), fun T hT ↦ Sublattice.coe_eq_univ.mp <|
      Set.eq_univ_iff_forall.mpr ?_⟩
  obtain ⟨t, htT, htM⟩ := Set.not_subset.mp hT.not_ge
  cases t with
  | false => exact absurd rfl htM
  | true => intro b; cases b <;> [exact hT.le rfl; exact htT]

theorem not_isZeroOneSublattice_boolBotSublattice : ¬ IsZeroOneSublattice boolBotSublattice := by
  rw [isZeroOneSublattice_iff]; intro h; have ht := h.2; simp [boolBotSublattice] at ht

theorem isMaximalSublattice_boolTopSublattice : IsMaximalSublattice boolTopSublattice := by
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ absurd (htop ▸ Sublattice.mem_top false : false ∈ boolTopSublattice)
      (by simp [boolTopSublattice]), fun T hT ↦ Sublattice.coe_eq_univ.mp <|
      Set.eq_univ_iff_forall.mpr ?_⟩
  obtain ⟨t, htT, htM⟩ := Set.not_subset.mp hT.not_ge
  cases t with
  | false => intro b; cases b <;> [exact htT; exact hT.le rfl]
  | true => exact absurd rfl htM

theorem not_isZeroOneSublattice_boolTopSublattice : ¬ IsZeroOneSublattice boolTopSublattice := by
  rw [isZeroOneSublattice_iff]; intro h; have hb := h.1; simp [boolTopSublattice] at hb

/-- Disproof of unqualified `(0,1)`-ness for maximal sublattices. -/
theorem erratum1_not_forall_isZeroOneSublattice :
    ¬ (∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] (M : Sublattice L),
      IsMaximalSublattice M → IsZeroOneSublattice M) := fun h ↦
  not_isZeroOneSublattice_boolBotSublattice (h Bool boolBotSublattice
    isMaximalSublattice_boolBotSublattice)

/-- In `Bool` with `S = {true}`, `⊥ ∈ complSet S` has no strict canonical joinand. -/
theorem erratum2_bool_no_scj :
    (⊥ : Bool) ∈ complSet boolTopSublattice ∧
      ¬ ∃ j : Bool, IsStrictCanonicalJoinand boolTopSublattice j (⊥ : Bool) := by
  refine ⟨by simp [boolTopSublattice], ?_⟩
  rintro ⟨j, hj⟩
  have hj_bot : j = ⊥ := le_bot_iff.mp hj.le
  rw [isStrictCanonicalJoinand_iff] at hj
  exact hj.1.1 (hj_bot ▸ isMin_bot)

/-- Disproof of unqualified strict-canonical-joinand existence in `SD_∨` lattices. -/
theorem erratum2_not_forall_exists_scj :
    ¬ (∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Lattice.IsJoinSemidistributive L]
      (S : Sublattice L) (x : L), x ∈ complSet S → ∃ j : L, IsStrictCanonicalJoinand S j x) :=
  fun h ↦ erratum2_bool_no_scj.2 (h Bool boolTopSublattice (⊥ : Bool) erratum2_bool_no_scj.1)

/-- In `ex63Perm` at `j = 7` (1-based `8`), `evalComplDesc ex63Perm (.union 7)` is the complement
of a maximal sublattice, whereas neither single interval `[(7), C_i(7)]` is the complement of a
sublattice. -/
theorem erratum3a_ex63_union_not_single_interval :
    (∃ M : Sublattice (permClosure ex63Perm).Closeds,
      IsMaximalSublattice M ∧ complSet M = evalComplDesc ex63Perm (.union 7)) ∧
      ¬ IsSublattice (Set.Icc (ptClosed (permClosure ex63Perm) 7)
        (cgChainPt (permClosure ex63Perm) (permChains ex63Perm) (permClosure_eq_iInter ex63Perm)
          0 7))ᶜ ∧
      ¬ IsSublattice (Set.Icc (ptClosed (permClosure ex63Perm) 7)
        (cgChainPt (permClosure ex63Perm) (permChains ex63Perm) (permClosure_eq_iInter ex63Perm)
          1 7))ᶜ := by
  obtain ⟨M, hM, hMC⟩ := (ex63Perm_complements_iff _).mpr
    (List.mem_map.mpr ⟨.union 7, by simp [ex63ExpectedDescs], rfl⟩)
  have hnot : ∀ i : Fin 2, ¬ IsSublattice (Set.Icc (ptClosed (permClosure ex63Perm) 7)
      (cgChainPt (permClosure ex63Perm) (permChains ex63Perm) (permClosure_eq_iInter ex63Perm)
        i 7))ᶜ := fun i his ↦ by
    let T : Sublattice (permClosure ex63Perm).Closeds := Sublattice.ofIsSublattice _ his
    have hMT : M ≤ T := fun z hzM hzI ↦ (mem_complSet_iff M z).mp (hMC ▸ by
      rw [evalComplDesc_union]; fin_cases i <;> [exact Or.inl hzI; exact Or.inr hzI]) hzM
    have hi_cases : i = 0 ∨ i = 1 :=
      match i with
      | ⟨0, _⟩ => Or.inl (Fin.ext rfl)
      | ⟨1, _⟩ => Or.inr (Fin.ext rfl)
    have hnot_mem : cgChainPt (permClosure ex63Perm) (permChains ex63Perm)
        (permClosure_eq_iInter ex63Perm) (otherIdx i) 7 ∈ T ∧
        cgChainPt (permClosure ex63Perm) (permChains ex63Perm)
          (permClosure_eq_iInter ex63Perm) (otherIdx i) 7 ∉ M := by
      refine ⟨fun hI ↦ ?_, fun hmem ↦ (mem_complSet_iff M _).mp (hMC ▸ ?_) hmem⟩
      · rcases hi_cases with rfl | rfl
        · have h9 : (9 : Fin 10) ∈ (cgChainPt (permClosure ex63Perm) (permChains ex63Perm)
              (permClosure_eq_iInter ex63Perm) 0 7 : Set (Fin 10)) :=
            hI.2 (by rw [mem_cgChainPt_iff, otherIdx_zero, permChains_one_le_iff]; decide)
          rw [mem_cgChainPt_iff, permChains_zero_le_iff] at h9; revert h9; decide
        · have h1 : (1 : Fin 10) ∈ (cgChainPt (permClosure ex63Perm) (permChains ex63Perm)
              (permClosure_eq_iInter ex63Perm) 1 7 : Set (Fin 10)) :=
            hI.2 (by rw [mem_cgChainPt_iff, otherIdx_one, permChains_zero_le_iff]; decide)
          rw [mem_cgChainPt_iff, permChains_one_le_iff] at h1; revert h1; decide
      · rw [evalComplDesc_union]; rcases hi_cases with rfl | rfl
        · rw [otherIdx_zero]; exact Or.inr ⟨ptClosed_le_cgChainPt _ _ _ 1 7, le_rfl⟩
        · rw [otherIdx_one]; exact Or.inl ⟨ptClosed_le_cgChainPt _ _ _ 0 7, le_rfl⟩
    have hlt : M < T := lt_of_le_of_ne hMT fun heq ↦ hnot_mem.2 (heq ▸ hnot_mem.1)
    exact (hM.eq_top_of_lt hlt ▸ Sublattice.mem_top _ : ptClosed (permClosure ex63Perm) 7 ∈ T)
      ⟨le_rfl, ptClosed_le_cgChainPt _ _ _ i 7⟩
  exact ⟨⟨M, hM, hMC⟩, hnot 0, hnot 1⟩

private lemma perm_covBy_zero {n : ℕ} (p : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a < b)
    (hgap : ∀ z : Fin n, a < z → ¬ z < b) :
    cgChainPt (permClosure p) (permChains p) (permClosure_eq_iInter p) 0 a ⋖
      cgChainPt (permClosure p) (permChains p) (permClosure_eq_iInter p) 0 b := by
  rw [cgChainPt_covBy_iff]
  exact ⟨(permChains_zero_lt_iff p a b).mpr hab, fun z ha hb ↦
    hgap z ((permChains_zero_lt_iff p a z).mp ha) ((permChains_zero_lt_iff p z b).mp hb)⟩

private lemma perm_covBy_one {n : ℕ} (p : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : p.symm a < p.symm b)
    (hgap : ∀ z : Fin n, p.symm a < p.symm z → ¬ p.symm z < p.symm b) :
    cgChainPt (permClosure p) (permChains p) (permClosure_eq_iInter p) 1 a ⋖
      cgChainPt (permClosure p) (permChains p) (permClosure_eq_iInter p) 1 b := by
  rw [cgChainPt_covBy_iff]
  exact ⟨(permChains_one_lt_iff p a b).mpr hab, fun z ha hb ↦
    hgap z ((permChains_one_lt_iff p a z).mp ha) ((permChains_one_lt_iff p z b).mp hb)⟩

/-- In `ex63Perm` at `j = 9` (1-based `10`), `C 0 9 = ⊤`, so the literal universal implication
holds vacuously and `ptClosed c 9 ≠ C 0 9`, yet `[ptClosed c 9, C 0 9]` is not the complement
of any maximal sublattice. -/
theorem erratum3b_ex63_vacuous_top :
    let c := permClosure ex63Perm
    let C := cgChainPt c (permChains ex63Perm) (permClosure_eq_iInter ex63Perm)
    C 0 9 = ⊤ ∧
      (∀ x : Fin 10, C 0 9 ⋖ C 0 x → C 1 x < C 1 9) ∧
      ptClosed c 9 ≠ C 0 9 ∧
      (Set.Icc (ptClosed c 9) (C 0 9))ᶜ = Set.Icc (⊥ : c.Closeds) (C 0 8) ∧
      Set.Icc (⊥ : c.Closeds) (C 0 8) ⊂ ({ptClosed c 9}ᶜ : Set c.Closeds) ∧
      ¬ ∃ M : Sublattice c.Closeds, IsMaximalSublattice M ∧
        complSet M = Set.Icc (ptClosed c 9) (C 0 9) := by
  intro c C
  have htop : C 0 9 = ⊤ := Subtype.ext <| by
    rw [coe_cgChainPt, coe_top_closeds, Set.top_eq_univ]
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, permChains_zero_le_iff]
    exact Fin.le_last z
  have hne : ptClosed c 9 ≠ C 0 9 := fun heq ↦ by
    have h8 : (8 : Fin 10) ∈ c {9} := coe_ptClosed c 9 ▸ by
      rw [heq, mem_cgChainPt_iff, permChains_zero_le_iff]; decide
    obtain ⟨y, hy, h8y⟩ := Set.mem_iInter.mp (permClosure_eq_iInter ex63Perm {9} ▸ h8) 1
    rw [Set.mem_singleton_iff.mp hy, permChains_one_le_iff] at h8y; revert h8y; decide
  have hcov89 : C 0 8 ⋖ C 0 9 := perm_covBy_zero ex63Perm (by decide) (by decide)
  have hcompl_eq : (Set.Icc (ptClosed c 9) (C 0 9))ᶜ = Set.Icc (⊥ : c.Closeds) (C 0 8) := by
    obtain ⟨hunion, hdisj⟩ := ji10 (permClosure_eq_iInter ex63Perm) hcov89
    rw [show Set.Icc (⊥ : c.Closeds) (C 0 9) = Set.univ from by ext z; simp [htop]] at hunion
    ext z; simp only [Set.mem_compl_iff]
    exact ⟨fun hz ↦ (hunion.symm ▸ Set.mem_univ z).elim (fun h ↦ absurd h hz) id,
      fun hz hz' ↦ Set.disjoint_left.mp hdisj hz' hz⟩
  have hssub : Set.Icc (⊥ : c.Closeds) (C 0 8) ⊂ ({ptClosed c 9}ᶜ : Set c.Closeds) := by
    refine ssubset_iff_subset_ne.mpr ⟨fun z hz hpt ↦ ?_, fun heq ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hpt; subst hpt
      have h9 : (9 : Fin 10) ∈ (C 0 8 : Set (Fin 10)) := hz.2 ((ptClosed_le_iff c 9 _).mp le_rfl)
      rw [mem_cgChainPt_iff, permChains_zero_le_iff] at h9; revert h9; decide
    · have htop_in : (⊤ : c.Closeds) ∈ Set.Icc (⊥ : c.Closeds) (C 0 8) :=
        heq ▸ fun h ↦ hne (htop ▸ h.symm)
      have h9 : (9 : Fin 10) ∈ (C 0 8 : Set (Fin 10)) := htop_in.2 trivial
      rw [mem_cgChainPt_iff, permChains_zero_le_iff] at h9; revert h9; decide
  refine ⟨htop, fun x hcov ↦ False.elim ((htop ▸ hcov).lt.not_ge le_top), hne, hcompl_eq,
    hssub, ?_⟩
  rintro ⟨M, hM, hMC⟩
  have h01 := isZeroOneSublattice_of_hasTrivialChainIntersection (permClosure_eq_iInter ex63Perm)
    (by simp) ex63Perm_hasTrivialChainIntersection hM
  exact ((mem_complSet_iff M ⊤).not.mpr
    (not_not.mpr ((isZeroOneSublattice_iff M).mp h01).2)) (hMC ▸ ⟨le_top, htop ▸ le_rfl⟩)

/-- Permutation `![0, 2, 1]` on `Fin 3` giving chains `0 < 1 < 2` and `0 < 2 < 1`. -/
@[expose] def err3cPerm : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2

theorem convexDim_err3cPerm : (permClosure err3cPerm).convexDim = 2 := by
  have hc := isConvexGeometry_permClosure err3cPerm
  refine le_antisymm ?_ ?_
  · rw [hc.convexDim_le_iff, hasConvexDimAtMost_iff_exists_linearOrder]
    exact ⟨permChains err3cPerm, permClosure_eq_iInter err3cPerm⟩
  · by_contra! hlt
    have hle1 : (permClosure err3cPerm).convexDim ≤ 1 := by omega
    rw [hc.convexDim_le_iff, hasConvexDimAtMost_def, Set.hasConvexDimAtMost_one_iff] at hle1
    have hp (a : Fin 3) : (ptClosed (permClosure err3cPerm) a : Set (Fin 3)) ∈
        (permClosure err3cPerm).closedSetFamily := by
      rw [mem_closedSetFamily_iff]; exact (ptClosed _ _).2
    rcases hle1.2.total (hp 1) (hp 2) with h12 | h21
    · have h1_in : (1 : Fin 3) ∈ (ptClosed (permClosure err3cPerm) 2 : Set (Fin 3)) :=
        h12 ((ptClosed_le_iff _ 1 _).mp le_rfl)
      rw [coe_ptClosed, permClosure_eq_iInter] at h1_in
      obtain ⟨y, hy, h1y⟩ := Set.mem_iInter.mp h1_in 1
      rw [Set.mem_singleton_iff.mp hy, permChains_one_le_iff] at h1y; revert h1y; decide
    · have h2_in : (2 : Fin 3) ∈ (ptClosed (permClosure err3cPerm) 1 : Set (Fin 3)) :=
        h21 ((ptClosed_le_iff _ 2 _).mp le_rfl)
      rw [coe_ptClosed, permClosure_eq_iInter] at h2_in
      obtain ⟨y, hy, h2y⟩ := Set.mem_iInter.mp h2_in 0
      rw [Set.mem_singleton_iff.mp hy, permChains_zero_le_iff] at h2y; revert h2y; decide

theorem not_hasTrivialChainIntersection_err3cPerm :
    ¬ HasTrivialChainIntersection (permChains err3cPerm) := by
  rw [hasTrivialChainIntersection_iff]; intro h
  have h00 : ({0} : Set (Fin 3)) ∈ Set.linearOrderLowerSetFamily (permChains err3cPerm 0) := by
    intro x y hx hyx; rw [Set.mem_singleton_iff] at hx ⊢; subst hx
    rw [permChains_zero_le_iff] at hyx; exact Fin.ext (Nat.eq_zero_of_le_zero hyx)
  have h01 : ({0} : Set (Fin 3)) ∈ Set.linearOrderLowerSetFamily (permChains err3cPerm 1) := by
    intro x y hx hyx; rw [Set.mem_singleton_iff] at hx ⊢; subst hx
    rw [permChains_one_le_iff] at hyx
    have hy0 : (err3cPerm.symm y).val ≤ (err3cPerm.symm 0).val := hyx
    have hzero : err3cPerm.symm 0 = 0 := by decide
    rw [hzero] at hy0
    exact err3cPerm.symm.injective ((Fin.ext (Nat.eq_zero_of_le_zero hy0)).trans hzero.symm)
  rcases h {0} h00 h01 with hemp | huniv
  · exact Set.singleton_ne_empty (0 : Fin 3) hemp
  · exact absurd (huniv ▸ Set.mem_univ 1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3))) (by decide)

/-- The maximal sublattice `({⊥}ᶜ)` of `(permClosure err3cPerm).Closeds`. -/
def err3cMaxSublattice : Sublattice (permClosure err3cPerm).Closeds :=
  Sublattice.ofIsSublattice ({⊥}ᶜ)
    ⟨fun A hA B _ hAB ↦ hA (le_bot_iff.mp (hAB ▸ le_sup_left)),
     fun A hA B hB hAB ↦ by
      have mem_zero (X : (permClosure err3cPerm).Closeds) (hX : X ≠ ⊥) :
          (0 : Fin 3) ∈ (X : Set (Fin 3)) := by
        obtain ⟨z, hz⟩ : (X : Set (Fin 3)).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
          hX (Subtype.ext (by
            simp [hemp, (isConvexGeometry_permClosure err3cPerm).closure_empty]))
        rw [← X.2.closure_eq, permClosure_eq_iInter]
        refine Set.mem_iInter.mpr fun i ↦ ⟨z, hz, ?_⟩
        fin_cases i
        · rw [permChains_zero_le_iff]; exact Fin.zero_le z
        · rw [permChains_one_le_iff, show err3cPerm.symm 0 = 0 by decide]; exact Fin.zero_le _
      have h0AB : (0 : Fin 3) ∈ ((⊥ : (permClosure err3cPerm).Closeds) : Set (Fin 3)) :=
        hAB ▸ ⟨mem_zero A hA, mem_zero B hB⟩
      rw [coe_bot_closeds, Set.bot_eq_empty,
        (isConvexGeometry_permClosure err3cPerm).closure_empty] at h0AB
      exact h0AB⟩

/-- Disproof of Theorem 6.1 without trivial chain intersection: `M = ({⊥}ᶜ)` is maximal on
`Fin 3` (`cdim = 2`), yet `complSet M = {⊥}` does not satisfy `IsBigCGComplement`. -/
theorem erratum3c_not_isBigCGComplement :
    IsMaximalSublattice err3cMaxSublattice ∧
      complSet err3cMaxSublattice = {⊥} ∧
      ¬ (∃ j : Fin 3, ptClosed (permClosure err3cPerm) j ∈ complSet err3cMaxSublattice) ∧
      ¬ IsBigCGComplement (permClosure err3cPerm) (permChains err3cPerm)
        (permClosure_eq_iInter err3cPerm) (complSet err3cMaxSublattice) := by
  have hcompl : complSet err3cMaxSublattice = {⊥} := by rw [complSet_def]; exact compl_compl _
  have hmax : IsMaximalSublattice err3cMaxSublattice := by
    rw [isMaximalSublattice_iff_isCoatom]
    refine ⟨fun htop ↦ (htop ▸ Sublattice.mem_top ⊥ :
        (⊥ : (permClosure err3cPerm).Closeds) ∈ err3cMaxSublattice) rfl,
      fun T hMT ↦ Sublattice.coe_eq_univ.mp <| Set.eq_univ_iff_forall.mpr fun A ↦ ?_⟩
    obtain ⟨t, htT, htM⟩ := Set.not_subset.mp hMT.not_ge
    have hbotT : (⊥ : (permClosure err3cPerm).Closeds) ∈ T :=
      (by_contra fun hne ↦ htM hne : t = ⊥) ▸ htT
    by_cases hA : A = ⊥
    · exact hA ▸ hbotT
    · exact hMT.le hA
  have hno_pt : ¬ ∃ j : Fin 3, ptClosed (permClosure err3cPerm) j ∈
      complSet err3cMaxSublattice := by
    rintro ⟨j, hj⟩; rw [hcompl, Set.mem_singleton_iff] at hj
    have hj_mem : j ∈ ((⊥ : (permClosure err3cPerm).Closeds) : Set (Fin 3)) :=
      hj ▸ (ptClosed_le_iff _ j _).mp le_rfl
    rw [coe_bot_closeds, Set.bot_eq_empty,
      (isConvexGeometry_permClosure err3cPerm).closure_empty] at hj_mem
    exact hj_mem
  refine ⟨hmax, hcompl, hno_pt, fun hbig ↦ ?_⟩
  rw [isBigCGComplement_iff] at hbig
  rcases hbig with ⟨j, i, _, _, _, hC⟩ | ⟨j, i, _, _, _, _, hC⟩ | ⟨j, _, _, _, _, _, hC⟩
  · exact hno_pt ⟨j, hC ▸ ⟨le_rfl, ptClosed_le_cgChainPt _ _ _ i j⟩⟩
  · exact hno_pt ⟨j, hC ▸ ⟨le_rfl, ptClosed_le_cgChainPt _ _ _ i j⟩⟩
  · exact hno_pt ⟨j, hC ▸ Or.inl ⟨le_rfl, ptClosed_le_cgChainPt _ _ _ 0 j⟩⟩

/-- Permutation `![2, 0, 1]` on `Fin 3` refuting the literal Lemma 6.3(3). -/
@[expose] def err4Perm : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- Counterexample to literal Lemma 6.3(3) on `Fin 3`: `C 0 0 ⋖ C 0 1` and `C 1 0 ⋖ C 1 1`, yet
`C 0 0 ≠ cgMeetIrred ... 0 0`. -/
theorem erratum4_fin3_counterexample :
    let c := permClosure err4Perm
    let L := permChains err4Perm
    let C := cgChainPt c L (permClosure_eq_iInter err4Perm)
    C 0 0 ⋖ C 0 1 ∧ C 1 0 ⋖ C 1 1 ∧ C 0 0 ≠ cgMeetIrred c L 0 0 := by
  intro c L C
  have hcov0 : C 0 0 ⋖ C 0 1 := perm_covBy_zero err4Perm (by decide) (by decide)
  have hcov1 : C 1 0 ⋖ C 1 1 := perm_covBy_one err4Perm (by decide) (by decide)
  refine ⟨hcov0, hcov1, fun heq ↦ ?_⟩
  rcases cgMeetIrred_eq_top_or_infIrred c L 0 0 with htop | hinf
  · exact hcov0.lt.ne_top (htop ▸ heq)
  · have hmeet : C 0 1 ⊓ C 1 0 = C 0 0 := Subtype.ext <| by
      rw [coe_inf_closeds, coe_cgChainPt, coe_cgChainPt, coe_cgChainPt]; ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, permChains_zero_le_iff,
        permChains_one_le_iff]; revert z; decide
    rcases (heq ▸ hinf).2 hmeet with h1 | h2
    · exact hcov0.lt.ne h1.symm
    · have h2mem : (2 : Fin 3) ∈ (C 0 0 : Set (Fin 3)) := by
        rw [← h2, mem_cgChainPt_iff, permChains_one_le_iff]; decide
      rw [mem_cgChainPt_iff, permChains_zero_le_iff] at h2mem; revert h2mem; decide

/-- Counterexample to literal Lemma 6.3(3) in `ex63Perm` at `x = 5` (1-based `6`):
`C 0 5 ⋖ C 0 6` and `C 1 5 ⋖ C 1 6`, yet `C 1 5 ≠ cgMeetIrred ... 1 5`. -/
theorem erratum4_ex63_counterexample :
    let c := permClosure ex63Perm
    let L := permChains ex63Perm
    let C := cgChainPt c L (permClosure_eq_iInter ex63Perm)
    C 0 5 ⋖ C 0 6 ∧ C 1 5 ⋖ C 1 6 ∧ C 1 5 ≠ cgMeetIrred c L 1 5 := by
  intro c L C
  have hcov0 : C 0 5 ⋖ C 0 6 := perm_covBy_zero ex63Perm (by decide) (by decide)
  have hcov1 : C 1 5 ⋖ C 1 6 := perm_covBy_one ex63Perm (by decide) (by decide)
  refine ⟨hcov0, hcov1, fun heq ↦ ?_⟩
  rcases cgMeetIrred_eq_top_or_infIrred c L 1 5 with htop | hinf
  · exact hcov1.lt.ne_top (htop ▸ heq)
  · have hmeet : C 1 6 ⊓ C 0 5 = C 1 5 := Subtype.ext <| by
      rw [coe_inf_closeds, coe_cgChainPt, coe_cgChainPt, coe_cgChainPt]; ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, permChains_zero_le_iff,
        permChains_one_le_iff]; revert z; decide
    rcases (heq ▸ hinf).2 hmeet with h1 | h2
    · exact hcov1.lt.ne h1.symm
    · have h0mem : (0 : Fin 10) ∈ (C 1 5 : Set (Fin 10)) := by
        rw [← h2, mem_cgChainPt_iff, permChains_zero_le_iff]; decide
      rw [mem_cgChainPt_iff, permChains_one_le_iff] at h0mem; revert h0mem; decide

/-- Permutation `![2, 0, 3, 4, 1]` on `Fin 5` refuting the literal Lemma 6.4(3). -/
@[expose] def err5Perm : Equiv.Perm (Fin 5) where
  toFun := ![2, 0, 3, 4, 1]
  invFun := ![1, 4, 0, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- Counterexample to literal Lemma 6.4(3) on `Fin 5` at `j = 2`: `C 0 2 ⋖ C 0 3`,
`C 1 2 ⋖ C 1 0`, `3 ∉ C 1 2`, yet `[(2), C 0 2]ᶜ` is a (non-maximal) sublattice. -/
theorem erratum5_fin5_counterexample :
    let c := permClosure err5Perm
    let L := permChains err5Perm
    let C := cgChainPt c L (permClosure_eq_iInter err5Perm)
    C 0 2 ⋖ C 0 3 ∧ C 1 2 ⋖ C 1 0 ∧
      (3 : Fin 5) ∉ (C 1 2 : Set (Fin 5)) ∧
      ∃ hsub : IsSublattice (Set.Icc (ptClosed c 2) (C 0 2))ᶜ,
        ¬ IsMaximalSublattice (Sublattice.ofIsSublattice _ hsub) := by
  intro c L C
  have hcov0 : C 0 2 ⋖ C 0 3 := perm_covBy_zero err5Perm (by decide) (by decide)
  have hcov1 : C 1 2 ⋖ C 1 0 := perm_covBy_one err5Perm (by decide) (by decide)
  have hnot3 : (3 : Fin 5) ∉ (C 1 2 : Set (Fin 5)) := by
    rw [mem_cgChainPt_iff, permChains_one_le_iff]; decide
  have hsub : IsSublattice (Set.Icc (ptClosed c 2) (C 0 2))ᶜ := by
    refine ⟨supClosed_compl_Icc_ptClosed_cgChainPt (permClosure_eq_iInter err5Perm) 0 2,
      fun A hA B hB hAB ↦ ?_⟩
    have hmem3 (X : c.Closeds) (hXn : X ∉ Set.Icc (ptClosed c 2) (C 0 2))
        (h2X : (2 : Fin 5) ∈ (X : Set (Fin 5))) : (3 : Fin 5) ∈ (X : Set (Fin 5)) := by
      obtain ⟨z, hzX, hzC⟩ := Set.not_subset.mp
        (fun hle ↦ hXn ⟨(ptClosed_le_iff c 2 X).mpr h2X, hle⟩)
      rw [mem_cgChainPt_iff, permChains_zero_le_iff] at hzC
      fin_cases z <;> try exact False.elim (hzC (by decide))
      · exact hzX
      · rw [← X.2.closure_eq, permClosure_eq_iInter]
        refine Set.mem_iInter.mpr fun i ↦ ⟨4, hzX, ?_⟩
        fin_cases i
        · rw [permChains_zero_le_iff]; decide
        · rw [permChains_one_le_iff]; decide
    have h2AB : (2 : Fin 5) ∈ ((A ⊓ B : c.Closeds) : Set (Fin 5)) :=
      (ptClosed_le_iff c 2 _).mp hAB.1
    have h3AB : (3 : Fin 5) ∈ (C 0 2 : Set (Fin 5)) :=
      hAB.2 ⟨hmem3 A hA h2AB.1, hmem3 B hB h2AB.2⟩
    rw [mem_cgChainPt_iff, permChains_zero_le_iff] at h3AB; revert h3AB; decide
  exact ⟨hcov0, hcov1, hnot3, hsub, theyarecomps_3_not_isMaximalSublattice
    (permClosure_eq_iInter err5Perm) (isConvexGeometry_permClosure err5Perm)
    (x_seq := ![3, 0]) (i := 0) (by decide) hcov0 (by rw [otherIdx_zero]; exact hcov1)
    (by rw [otherIdx_zero]; exact hnot3) _ rfl⟩

/-- Disproof of literal `Hypothesis 4` without the `(0,1)`-sublattice guard (`⊥ ∈ M`),
witnessed on `err3cPerm` (`convexDim = 2`) with `M = {⊥}ᶜ`. -/
theorem erratum6_not_literal_hypothesis4 :
    ¬ (∀ (X : Type) [Finite X] (c : ClosureOperator (Set X)), c.IsConvexGeometry →
      ∀ (M : Sublattice c.Closeds), IsMaximalSublattice M →
        ∀ x ∈ complSet M,
          ∃ m ∈ M, m ⋖ x ∧ Set.Icc (⊥ : c.Closeds) m ⊆ (M : Set c.Closeds)) := by
  intro h
  obtain ⟨hmax, hcompl, -, -⟩ := erratum3c_not_isBigCGComplement
  have hbot : (⊥ : (permClosure err3cPerm).Closeds) ∈ complSet err3cMaxSublattice := by
    rw [hcompl]; exact Set.mem_singleton _
  obtain ⟨m, -, hcov, -⟩ := h (Fin 3) (permClosure err3cPerm)
    (isConvexGeometry_permClosure err3cPerm) err3cMaxSublattice hmax ⊥ hbot
  exact hcov.lt.not_ge bot_le

/-- Counterexample to literal `Corollary 6.6` when `HasTrivialChainIntersection` and the
`(0,1)`-guard are omitted: `(permClosure err3cPerm).convexDim = 2`, `err3cMaxSublattice` is
maximal, `⊥ ∈ complSet err3cMaxSublattice`, yet no `m` covers below `⊥`. -/
theorem erratum6_cor67_literal_counterexample :
    (permClosure err3cPerm).convexDim = 2 ∧
      IsMaximalSublattice err3cMaxSublattice ∧
      (⊥ : (permClosure err3cPerm).Closeds) ∈ complSet err3cMaxSublattice ∧
      ¬ ∃ m ∈ err3cMaxSublattice, m ⋖ (⊥ : (permClosure err3cPerm).Closeds) := by
  obtain ⟨hmax, hcompl, -, -⟩ := erratum3c_not_isBigCGComplement
  refine ⟨convexDim_err3cPerm, hmax, hcompl ▸ Set.mem_singleton _, ?_⟩
  rintro ⟨m, -, hcov⟩
  exact hcov.lt.not_ge bot_le

/-- Counterexample to literal `Note` after Lemma 6.4 (case `1b`) on `ex63Perm` at
`j = 5` (1-based `6`), where `(6) ∈ C_1`: `C 1 5 ≠ cgMeetIrred ... 1 5`, whereas the repaired
subscript `C (otherIdx 1) 5 = C 0 5 = cgMeetIrred ... 0 5` holds. -/
theorem erratum7_ex63_note1b_counterexample :
    let c := permClosure ex63Perm
    let L := permChains ex63Perm
    let C := cgChainPt c L (permClosure_eq_iInter ex63Perm)
    C 0 5 ⋖ C 0 6 ∧ C 1 5 ⋖ C 1 6 ∧
      ptClosed c 6 = C 1 6 ∧
      C 1 5 ≠ cgMeetIrred c L 1 5 ∧
      C 0 5 = cgMeetIrred c L 0 5 := by
  intro c L C
  obtain ⟨hcov0, hcov1, hne1⟩ := erratum4_ex63_counterexample
  have hpt6 : ptClosed c 6 = C 1 6 := by
    refine le_antisymm (ptClosed_le_cgChainPt c L (permClosure_eq_iInter ex63Perm) 1 6) ?_
    intro z hz
    rw [mem_cgChainPt_iff, permChains_one_le_iff] at hz
    rw [coe_ptClosed, permClosure_eq_iInter]
    refine Set.mem_iInter.mpr fun i ↦ ⟨6, rfl, ?_⟩
    fin_cases i
    · rw [permChains_zero_le_iff]; revert z hz; decide
    · rw [permChains_one_le_iff]; exact hz
  have heq0 := theyarecomps_1b_cgMeetIrred (permClosure_eq_iInter ex63Perm)
    (isConvexGeometry_permClosure ex63Perm) hcov0 hcov1 hpt6
  rw [otherIdx_one] at heq0
  exact ⟨hcov0, hcov1, hpt6, hne1, heq0⟩

end CoatWitnessAndErrata

end Papers.arxiv_2507_22682
