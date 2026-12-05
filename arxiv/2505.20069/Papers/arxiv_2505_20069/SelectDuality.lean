module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.DQBFGrow
import Mathlib.Tactic.Linarith

/-!
# The `Select(Π φ)` to `Duality(Π φ)` Reduction Example (`mainlncs.tex:882–904`)

This module formalizes the worked example from Section 3.2 showing how `IndExtFrege + ∀red`
reduces `Select(Π φ)` to `Duality(Π φ)` in `O(n + propSize φ)` steps via independent extension
variables eliminating dependence on `u`.

## Main definitions

- `Papers.arxiv_2505_20069.dualityPrefix`, `Papers.arxiv_2505_20069.selectPrefix`.

## Main results

- `Papers.arxiv_2505_20069.select_to_duality`: polynomial-size `IndExtFrege + ∀red` reduction
  from `Select(Π φ)` to `Duality(Π φ)` (`mainlncs.tex:882–904`).
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-- Universal selector variable `u = 0` for the `Select` / `Duality` example. -/
@[expose] def sdU : ℕ := 0

/-- Primary variable `x_i = 2 * i + 1` in the `Select` / `Duality` encoding. -/
@[expose] def sdX (i : ℕ) : ℕ := 2 * i + 1

/-- Shadow variable `x'_i = 2 * i + 2` in the `Select` / `Duality` encoding. -/
@[expose] def sdX' (i : ℕ) : ℕ := 2 * i + 2

/-- Prefix binders of `Duality(Π φ)` for `n` quantifier pairs:
`∃ x'_0 ∀ x_0 ∃ x_1 ∀ x'_1 ... ∃ x'_{2n-2} ∀ x_{2n-2} ∃ x_{2n-1} ∀ x'_{2n-1}`. -/
def dualityBinders : ℕ → List (Bool × ℕ)
  | 0 => []
  | n + 1 => dualityBinders n ++
      [(true, sdX' (2 * n)), (false, sdX (2 * n)),
       (true, sdX (2 * n + 1)), (false, sdX' (2 * n + 1))]

private theorem mem_dualityBinders_lt {n : ℕ} {p : Bool × ℕ} (hp : p ∈ dualityBinders n) :
    1 ≤ p.2 ∧ p.2 ≤ 4 * n := by
  induction n with
  | zero => simp [dualityBinders] at hp
  | succ n ih =>
    simp only [dualityBinders, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl | rfl | rfl
    · have := ih hp; omega
    · simp [sdX']; omega
    · simp [sdX]; omega
    · simp [sdX]; omega
    · simp [sdX']; omega

private theorem nodup_dualityBinders (n : ℕ) : ((dualityBinders n).map Prod.snd).Nodup := by
  induction n with
  | zero => simp [dualityBinders]
  | succ n ih =>
    simp only [dualityBinders, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨ih, ?_, fun a ha b hb => ?_⟩
    · simp [sdX, sdX']; omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      have hlt := (mem_dualityBinders_lt hp).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> (simp [sdX, sdX']; omega)

/-- Prenex prefix of `Duality(Π φ)` on `2n` variable pairs (`mainlncs.tex:889`). -/
def dualityPrefix (n : ℕ) : PrenexPrefix ℕ :=
  ⟨dualityBinders n, nodup_dualityBinders n⟩

/-- Prenex prefix of `Select(Π φ)`: `∀ u` prepended to `dualityPrefix n` (`mainlncs.tex:891`). -/
def selectPrefix (n : ℕ) : PrenexPrefix ℕ :=
  ⟨(false, sdU) :: dualityBinders n, by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_dualityBinders n⟩
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 h
    have := (mem_dualityBinders_lt hp).1
    simp [sdU] at hpeq; omega⟩

/-- Rename variables `sdX i ↦ sdX' i` for the mirrored copy `φ(X')`. -/
def mirrorSub (i : ℕ) : Proposition ℕ :=
  if i % 2 = 1 then .atom (i + 1) else .atom i

private theorem sch_or_elim_cond_pos :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.imp (Proposition.neg (.atom 1)) (propIff (.atom 0) (.atom 2)))
        (.or (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_or_elim_cond_neg :
    IsTautology (Proposition.imp
      (.or (Proposition.neg (.atom (0 : Fin 3))) (Proposition.neg (.atom 1)))
      (.imp (.imp (.atom 1) (propIff (.atom 0) (.atom 2)))
        (.or (Proposition.neg (.atom 2)) (Proposition.neg (.atom 1))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_or_drop_falsum :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 1)) .falsum) (.atom 0)) := by
  intro σ; simp [Proposition.eval_imp_bool, Proposition.eval_or_bool]

private theorem sch_or_drop_neg_verum :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 1)) (Proposition.neg Proposition.verum))
      (.atom 0)) := by
  intro σ; simp [Proposition.eval_imp_bool, Proposition.eval_or_bool]

private theorem sch_unit_indExt_iff :
    IsTautology (Proposition.imp (.imp (.and (.atom (0 : Fin 3)) Proposition.verum)
      (propIff (.atom 1) (.and (.atom 2) Proposition.verum)))
      (.imp (.atom 0) (propIff (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

/-- **Example `Select → Duality` (`mainlncs.tex:882–904`)**: from the `Select(Π φ)` matrix
`[φ(X) ∨ u, ¬φ(X') ∨ ¬u]` under prefix `selectPrefix n`, `IndExtFrege + ∀red` introduces `2n`
independent extension variables `y_0, ..., y_{2n-1}` independent of `u` (with the exact dependency
sets of `Duality(Π φ)`) and derives both `φ(Y)` and `¬φ(Y')` in `O(n + propSize φ)` steps. -/
theorem select_to_duality :
    ∃ k B : ℕ, ∀ (n : ℕ) (φ : Proposition ℕ),
      (∀ v ∈ propVars φ, ∃ i < 2 * n, v = sdX i) →
      let pfx0 := (selectPrefix n).toDQBFPrefix
      let φX' := φ.subst mirrorSub
      let mat := [.or φ (.atom sdU), .or (Proposition.neg φX') (Proposition.neg (.atom sdU))]
      ∃ pfx2 L₂, ∃ y : ℕ → ℕ,
        IndExtGrows pfx0 mat pfx0 [] pfx2 L₂ (k * (n + propSize φ + 1)) (B * (propSize φ + 1)) ∧
        (∀ i < 2 * n, y i ∈ pfx2.existVars ∧ sdU ∉ pfx2.deps (y i)) ∧
        (∀ i < n, pfx2.deps (y (2 * i + 1)) = pfx0.deps (sdX (2 * i + 1)) \ {sdU}) ∧
        (∀ i < n, pfx2.deps (y (2 * i)) = pfx0.deps (sdX' (2 * i)) \ {sdU}) ∧
        φ.subst (fun v => if v % 2 = 1 ∧ ((v - 1) / 2) % 2 = 1
          then .atom (y ((v - 1) / 2)) else .atom v) ∈ L₂ ∧
        Proposition.neg (φX'.subst (fun v => if v % 2 = 0 ∧ 2 ≤ v ∧ ((v - 2) / 2) % 2 = 0
          then .atom (y ((v - 2) / 2)) else .atom v)) ∈ L₂ := by
  obtain ⟨cS, BS, hS⟩ := frege_cond_subst_equiv (V := ℕ)
  obtain ⟨n1, B1, h1⟩ := frege_taut3 _ sch_or_elim_cond_pos
  obtain ⟨n2, B2, h2⟩ := frege_taut3 _ sch_or_elim_cond_neg
  obtain ⟨nF, BF, hF⟩ := frege_taut1 _ sch_or_drop_falsum
  obtain ⟨nNV, BNV, hNV⟩ := frege_taut1 _ sch_or_drop_neg_verum
  obtain ⟨nU, BU, hU⟩ := frege_taut3 _ sch_unit_indExt_iff
  let k := 4 * (cS + n1 + n2 + nF + nNV + nU + 12)
  let B := 24 * (BS + B1 + B2 + BF + BNV + BU + 12)
  refine ⟨k, B, fun n φ hφvars => ?_⟩
  have hbind_mem : ∀ i < n,
      (true, sdX' (2 * i)) ∈ dualityBinders n ∧
      (false, sdX (2 * i)) ∈ dualityBinders n ∧
      (true, sdX (2 * i + 1)) ∈ dualityBinders n ∧
      (false, sdX' (2 * i + 1)) ∈ dualityBinders n := by
    clear φ hφvars
    intro i hi
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases him : i < m
      · obtain ⟨a, b, c, d⟩ := ih him
        exact ⟨List.mem_append_left _ a, List.mem_append_left _ b,
          List.mem_append_left _ c, List.mem_append_left _ d⟩
      · have heq : i = m := by omega
        subst heq
        simp [dualityBinders]
  intro pfx0 φX' mat
  have hsdU_in : sdU ∈ pfx0.univVars := by
    have hmem := (selectPrefix n).mem_univVars_iff sdU
    exact hmem.2 (by simp [selectPrefix])
  have hsdU_not_E : sdU ∉ pfx0.existVars := Finset.disjoint_left.1 pfx0.disjoint hsdU_in
  have hX_all : ∀ i < 2 * n, sdX i ∈ pfx0.allVars ∧ sdX' i ∈ pfx0.allVars := by
    intro i hi
    have hq := hbind_mem (i / 2) (by omega)
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · have hm : m < n := by omega
      obtain ⟨h1', h2', _, _⟩ := hbind_mem m hm
      have hU2 : sdX (2 * m) ∈ pfx0.univVars :=
        ((selectPrefix n).mem_univVars_iff _).2 (List.mem_cons_of_mem _ h2')
      have hE1 : sdX' (2 * m) ∈ pfx0.existVars :=
        ((selectPrefix n).mem_existVars_iff _).2 (List.mem_cons_of_mem _ h1')
      exact ⟨Finset.mem_union_left _ hU2, Finset.mem_union_right _ hE1⟩
    · have hm : m < n := by omega
      obtain ⟨_, _, h3', h4'⟩ := hbind_mem m hm
      have hE3 : sdX (2 * m + 1) ∈ pfx0.existVars :=
        ((selectPrefix n).mem_existVars_iff _).2 (List.mem_cons_of_mem _ h3')
      have hU4 : sdX' (2 * m + 1) ∈ pfx0.univVars :=
        ((selectPrefix n).mem_univVars_iff _).2 (List.mem_cons_of_mem _ h4')
      exact ⟨Finset.mem_union_right _ hE3, Finset.mem_union_left _ hU4⟩
  have hφ_in_pfx0 : propVars φ ⊆ pfx0.allVars := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := hφvars v hv
    exact (hX_all i hi).1
  have hφX'_vars : ∀ v ∈ propVars φX', ∃ i < 2 * n, v = sdX' i := fun v hv => by
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.1 (propVars_subst_subset mirrorSub φ hv)
    obtain ⟨i, hi, rfl⟩ := hφvars w hw
    have hmod : sdX i % 2 = 1 := by simp [sdX]
    simp only [mirrorSub, hmod, ↓reduceIte, propVars_atom, Finset.mem_singleton] at hvw
    exact ⟨i, hi, by simp [sdX, sdX'] at hvw ⊢; omega⟩
  have hφX'_in_pfx0 : propVars φX' ⊆ pfx0.allVars := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := hφX'_vars v hv
    exact (hX_all i hi).2
  have hmat_vars : VarsInPrefix pfx0 mat := by
    intro L hL
    simp only [mat, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · intro w hw
      simp only [propVars_or, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hφ_in_pfx0 hw
      · exact Finset.mem_union_left _ hsdU_in
    · intro w hw
      simp only [propVars_or, propVars_neg, propVars_atom, Finset.mem_union,
        Finset.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hφX'_in_pfx0 hw
      · exact Finset.mem_union_left _ hsdU_in
  -- Step 1: emit the two matrix lines.
  have hg_ax1 := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := mat) (pfx1 := pfx0) (L₁ := [])
    (List.mem_cons_self) (hmat_vars _ List.mem_cons_self)
  have hg_ax2 := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := mat) (pfx1 := pfx0)
    (L₁ := [.or φ (.atom sdU)])
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (hmat_vars _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hg_ax := hg_ax1.trans hg_ax2
  -- Step 2: inductively allocate `y (2*j)` (from `x'_{2j}` under `u`) and `y (2*j+1)` (from
  -- `x_{2j+1}` under `¬u`) for `j = 0, ..., n - 1`.
  have halloc : ∀ m ≤ n, ∃ pfxM Lm, ∃ y : ℕ → ℕ,
      IndExtGrows pfx0 mat pfx0 [.or (Proposition.neg φX') (Proposition.neg (.atom sdU)),
        .or φ (.atom sdU)] pfxM Lm ((2 * nU + 10) * m) (max (4 * BU + 20) 40) ∧
      pfxM.univVars = pfx0.univVars ∧
      (∀ j < m, y (2 * j) ∈ pfxM.existVars ∧
        pfxM.deps (y (2 * j)) = pfx0.deps (sdX' (2 * j)) \ {sdU} ∧
        .imp (.atom sdU) (propIff (.atom (sdX' (2 * j))) (.atom (y (2 * j)))) ∈ Lm) ∧
      (∀ j < m, y (2 * j + 1) ∈ pfxM.existVars ∧
        pfxM.deps (y (2 * j + 1)) = pfx0.deps (sdX (2 * j + 1)) \ {sdU} ∧
        .imp (Proposition.neg (.atom sdU))
          (propIff (.atom (sdX (2 * j + 1))) (.atom (y (2 * j + 1)))) ∈ Lm) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨pfx0, _, fun _ => 0, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        by simp, by simp⟩
    | succ m ih =>
      obtain ⟨pfxM, Lm, ym, hgm, hUm, hEven, hOdd⟩ := ih (by omega)
      have hLm := hgm.varsInPrefix (hg_ax.varsInPrefix (by intro _ h; simp at h))
      have hsdU_m : sdU ∈ pfxM.univVars := hUm ▸ hsdU_in
      -- Allocate `y_e` for `sdX' (2*m)` under `α = [(sdU, true)]`.
      have hx'E : sdX' (2 * m) ∈ pfx0.existVars :=
        ((selectPrefix n).mem_existVars_iff _).2 (List.mem_cons_of_mem _ (hbind_mem m (by omega)).1)
      have hx'm : sdX' (2 * m) ∈ pfxM.allVars :=
        Finset.mem_union_right _ (hgm.1.2.1 hx'E)
      obtain ⟨pfxA, ye, hge, _, hyeE, hUa, hdepe⟩ :=
        IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := mat) (L₁ := Lm)
          [(sdU, true)] [(sdX' (2 * m), true)] hmat_vars hLm hgm.1
          (by simp [hsdU_m]) (by simp [hx'm])
      have hLa := hge.varsInPrefix hLm
      have hdepe_eq : pfxA.deps ye = pfx0.deps (sdX' (2 * m)) \ {sdU} := by
        rw [hdepe]; ext w
        simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps, pfxM.depSet_exist (hgm.1.2.1 hx'E),
          hgm.1.2.2 _ hx'E]
      -- Derive `u → (x'_{2m} ↔ y_e)`.
      set fe := indExtAndFormula [(sdU, true)] ye [(sdX' (2 * m), true)]
      have hfe_eq : fe = .imp (.and (.atom sdU) Proposition.verum)
          (propIff (.atom ye) (.and (.atom (sdX' (2 * m))) Proposition.verum)) := by
        simp [fe, indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]
      have hUe := hU [fe] (.atom sdU) (.atom ye) (.atom (sdX' (2 * m)))
      change FregeBounded _ (.imp (.imp (.and (.atom sdU) Proposition.verum)
        (propIff (.atom ye) (.and (.atom (sdX' (2 * m))) Proposition.verum)))
        (.imp (.atom sdU) (propIff (.atom (sdX' (2 * m))) (.atom ye)))) _ _ at hUe
      rw [← hfe_eq] at hUe
      have hFe := hUe.mp (FregeBounded.hyp List.mem_cons_self)
      obtain ⟨La, hgfe, hiffe⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := mat)
        (pfx1 := pfxA) (L₁ := fe :: Lm)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLa _ List.mem_cons_self)
        (by intro w hw
            simp only [propIff_eq_and_imp, propVars_imp, propVars_and, propVars_atom,
              Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with rfl | (rfl | rfl) | (rfl | rfl)
            · exact Finset.mem_union_left _ (hUa ▸ hsdU_m)
            · exact Finset.mem_union_right _ (hge.1.2.1 (hgm.1.2.1 hx'E))
            · exact Finset.mem_union_right _ hyeE
            · exact Finset.mem_union_right _ hyeE
            · exact Finset.mem_union_right _ (hge.1.2.1 (hgm.1.2.1 hx'E)))
        hFe
      have hga := hge.trans hgfe
      -- Allocate `y_o` for `sdX (2*m+1)` under `α = [(sdU, false)]`.
      have hxE : sdX (2 * m + 1) ∈ pfx0.existVars :=
        ((selectPrefix n).mem_existVars_iff _).2
          (List.mem_cons_of_mem _ (hbind_mem m (by omega)).2.2.1)
      have hxa : sdX (2 * m + 1) ∈ pfxA.allVars :=
        Finset.mem_union_right _ ((hgm.1.trans hga.1).2.1 hxE)
      obtain ⟨pfxB, yo, hgo, _, hyoE, hUb, hdepo⟩ :=
        IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := mat) (L₁ := La)
          [(sdU, false)] [(sdX (2 * m + 1), true)] hmat_vars (hga.varsInPrefix hLm)
          (hgm.1.trans hga.1) (by simp [hUa, hsdU_m]) (by simp [hxa])
      have hLb := hgo.varsInPrefix (hga.varsInPrefix hLm)
      have hdepo_eq : pfxB.deps yo = pfx0.deps (sdX (2 * m + 1)) \ {sdU} := by
        rw [hdepo]; ext w
        simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps,
          pfxA.depSet_exist ((hgm.1.trans hga.1).2.1 hxE), (hgm.1.trans hga.1).2.2 _ hxE]
      -- Derive `¬u → (x_{2m+1} ↔ y_o)`.
      set fo := indExtAndFormula [(sdU, false)] yo [(sdX (2 * m + 1), true)]
      have hfo_eq : fo = .imp (.and (Proposition.neg (.atom sdU)) Proposition.verum)
          (propIff (.atom yo) (.and (.atom (sdX (2 * m + 1))) Proposition.verum)) := by
        simp [fo, indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true,
          litToProp_false]
      have hUo := hU [fo] (Proposition.neg (.atom sdU)) (.atom yo) (.atom (sdX (2 * m + 1)))
      change FregeBounded _ (.imp (.imp (.and (Proposition.neg (.atom sdU)) Proposition.verum)
        (propIff (.atom yo) (.and (.atom (sdX (2 * m + 1))) Proposition.verum)))
        (.imp (Proposition.neg (.atom sdU)) (propIff (.atom (sdX (2 * m +
          1))) (.atom yo)))) _ _ at hUo
      rw [← hfo_eq] at hUo
      have hFo := hUo.mp (FregeBounded.hyp List.mem_cons_self)
      obtain ⟨Lb, hgfo, hiffo⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := mat)
        (pfx1 := pfxB) (L₁ := fo :: La)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLb _ List.mem_cons_self)
        (by intro w hw
            simp only [propIff_eq_and_imp, Proposition.neg, propVars_imp, propVars_and,
              propVars_atom,
              propVars_bot, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with rfl | (rfl | rfl) | (rfl | rfl)
            · exact Finset.mem_union_left _ (hUb ▸ hUa ▸ hsdU_m)
            · exact Finset.mem_union_right _ (hgo.1.2.1 ((hgm.1.trans hga.1).2.1 hxE))
            · exact Finset.mem_union_right _ hyoE
            · exact Finset.mem_union_right _ hyoE
            · exact Finset.mem_union_right _ (hgo.1.2.1 ((hgm.1.trans hga.1).2.1 hxE)))
        hFo
      have hgb := hgo.trans hgfo
      have hgall := hgm.trans (hga.trans hgb)
      let y' : ℕ → ℕ := fun idx =>
        if idx = 2 * m then ye else if idx = 2 * m + 1 then yo else ym idx
      refine ⟨pfxB, Lb, y', hgall.mono ?_ ?_, hUb.trans (hUa.trans hUm), ?_, ?_⟩
      · nlinarith
      · have hszfe : propSize fe ≤ 40 := (propSize_indExtAndFormula_le _ _ _).trans (by simp)
        have hszfo : propSize fo ≤ 40 := (propSize_indExtAndFormula_le _ _ _).trans (by simp)
        have hsze : propSize (.imp (.atom sdU) (propIff (.atom (sdX' (2 * m))) (.atom ye))) ≤
          15 := by
          simp [propIff_eq_and_imp, propSize_imp, propSize_and, propSize_atom]
        have hszo : propSize (.imp (Proposition.neg (.atom sdU))
            (propIff (.atom (sdX (2 * m + 1))) (.atom yo))) ≤ 15 := by
          simp [propIff_eq_and_imp, Proposition.neg, propSize_imp, propSize_and, propSize_atom,
            propSize_bot]
        refine max_le (by omega)
          (max_le (max_le (by simp) ?_) (max_le (by simp) ?_))
        · refine max_le (max_le ?_ ?_) ?_
          · simp only [propSize_atom, max_self, one_mul]; omega
          · exact hszfe.trans (by omega)
          · exact hsze.trans (by omega)
        · refine max_le (max_le ?_ ?_) ?_
          · simp only [Proposition.neg, propSize_imp, propSize_atom, propSize_bot, max_self]
            have h3 : max (1 + 1 + 1) 1 = 3 := rfl
            rw [h3]; omega
          · exact hszfo.trans (by omega)
          · exact hszo.trans (by omega)
      · intro j hj
        by_cases hjm : j < m
        · have hne1 : 2 * j ≠ 2 * m := by omega
          have hne2 : 2 * j ≠ 2 * m + 1 := by omega
          obtain ⟨h1', h2', h3'⟩ := hEven j hjm
          simp only [y', hne1, hne2, ↓reduceIte]
          exact ⟨(hga.1.trans hgb.1).2.1 h1',
            ((hga.1.trans hgb.1).2.2 _ h1').trans h2', (hga.trans hgb).subset h3'⟩
        · have heq : j = m := by omega
          subst heq
          simp only [y', ↓reduceIte]
          exact ⟨hgb.1.2.1 hyeE, (hgb.1.2.2 _ hyeE).trans hdepe_eq, hgb.subset hiffe⟩
      · intro j hj
        by_cases hjm : j < m
        · have hne1 : 2 * j + 1 ≠ 2 * m := by omega
          have hne2 : 2 * j + 1 ≠ 2 * m + 1 := by omega
          obtain ⟨h1', h2', h3'⟩ := hOdd j hjm
          simp only [y', hne1, hne2, ↓reduceIte]
          exact ⟨(hga.1.trans hgb.1).2.1 h1',
            ((hga.1.trans hgb.1).2.2 _ h1').trans h2', (hga.trans hgb).subset h3'⟩
        · have heq : j = m := by omega
          subst heq
          have hne1 : 2 * j + 1 ≠ 2 * j := by omega
          simp only [y', hne1, ↓reduceIte]
          exact ⟨hyoE, hdepo_eq, hiffo⟩
  obtain ⟨pfxY, Ly, y, hgy, hUy, hEven, hOdd⟩ := halloc n le_rfl
  have hg1 := hg_ax.trans hgy
  have hLy := hg1.varsInPrefix (by intro _ h; simp at h)
  -- Step 3: substitute `x_{2i+1} ↦ y_{2i+1}` in `φ(X) ∨ u` under `¬u` and reduce `u = 0`.
  let fX : ℕ → Proposition ℕ := fun v =>
    if v % 2 = 1 ∧ ((v - 1) / 2) % 2 = 1 then .atom (y ((v - 1) / 2)) else .atom v
  have hsubX := hS Ly (Proposition.neg (.atom sdU)) fX 1 φ le_rfl
    (fun v => by dsimp only [fX]; split_ifs <;> simp) fun v hv => by
      obtain ⟨i, hi, rfl⟩ := hφvars v hv
      have hmod1 : sdX i % 2 = 1 := by simp [sdX]
      have hdiv : (sdX i - 1) / 2 = i := by simp [sdX]
      dsimp only [fX]; rw [hmod1, hdiv]
      by_cases hodd : i % 2 = 1
      · simp only [true_and, hodd, ↓reduceIte]
        have hi2 : 2 * (i / 2) + 1 = i := by omega
        right
        have := (hOdd (i / 2) (by omega)).2.2
        rwa [hi2] at this
      · simp [hodd]
  have h1' := h1 Ly φ (.atom sdU) (φ.subst fX)
  change FregeBounded Ly (.imp (.or φ (.atom sdU))
    (.imp (.imp (Proposition.neg (.atom sdU)) (propIff φ (φ.subst fX)))
      (.or (φ.subst fX) (.atom sdU)))) _ _ at h1'
  have hΦu_mem : .or φ (.atom sdU) ∈ Ly :=
    hgy.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hF_pos := (h1'.mp (FregeBounded.hyp hΦu_mem)).mp hsubX
  have hφY_vars : propVars (φ.subst fX) ⊆ pfxY.allVars := by
    refine (propVars_subst_subset fX φ).trans (Finset.biUnion_subset.2 fun v hv => ?_)
    obtain ⟨i, hi, rfl⟩ := hφvars v hv
    have hmod1 : sdX i % 2 = 1 := by simp [sdX]
    have hdiv : (sdX i - 1) / 2 = i := by simp [sdX]
    dsimp only [fX]; rw [hmod1, hdiv]
    by_cases hodd : i % 2 = 1
    · simp only [true_and, hodd, ↓reduceIte, propVars_atom, Finset.singleton_subset_iff]
      have hi2 : 2 * (i / 2) + 1 = i := by omega
      have := (hOdd (i / 2) (by omega)).1
      rw [hi2] at this
      exact Finset.mem_union_right _ this
    · simp only [hodd, and_false, ↓reduceIte, propVars_atom, Finset.singleton_subset_iff]
      exact (Finset.union_subset_union hg1.1.1 hg1.1.2.1) (hX_all i hi).1
  have hφY_noU : ∀ x ∈ propVars (.or (φ.subst fX) (.atom sdU)),
      x ∈ pfxY.existVars → sdU ∉ pfxY.deps x := by
    intro x hx hxE
    simp only [propVars_or, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.1 (propVars_subst_subset fX φ hx)
      obtain ⟨i, hi, rfl⟩ := hφvars v hv
      have hmod1 : sdX i % 2 = 1 := by simp [sdX]
      have hdiv : (sdX i - 1) / 2 = i := by simp [sdX]
      dsimp only [fX] at hxv; rw [hmod1, hdiv] at hxv
      by_cases hodd : i % 2 = 1
      · simp only [true_and, hodd, ↓reduceIte, propVars_atom, Finset.mem_singleton] at hxv
        subst hxv
        have hi2 : 2 * (i / 2) + 1 = i := by omega
        have hdep := (hOdd (i / 2) (by omega)).2.1
        rw [hi2] at hdep
        rw [hdep]; simp
      · simp only [hodd, and_false, ↓reduceIte, propVars_atom, Finset.mem_singleton] at hxv
        subst hxv
        have hev : 2 * (i / 2) = i := by omega
        have hU0 : sdX i ∈ pfx0.univVars := by
          rw [← hev]
          exact ((selectPrefix n).mem_univVars_iff _).2
            (List.mem_cons_of_mem _ (hbind_mem (i / 2) (by omega)).2.1)
        exact absurd (hUy ▸ hU0) (Finset.disjoint_right.1 pfxY.disjoint hxE)
    · exact absurd (hUy ▸ hsdU_in) (Finset.disjoint_right.1 pfxY.disjoint hxE)
  have hφY_not_u : sdU ∉ propVars (φ.subst fX) := by
    intro h
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.1 (propVars_subst_subset fX φ h)
    obtain ⟨i, hi, rfl⟩ := hφvars v hv
    have hmod1 : sdX i % 2 = 1 := by simp [sdX]
    have hdiv : (sdX i - 1) / 2 = i := by simp [sdX]
    dsimp only [fX] at hxv; rw [hmod1, hdiv] at hxv
    by_cases hodd : i % 2 = 1
    · simp only [true_and, hodd, ↓reduceIte, propVars_atom, Finset.mem_singleton] at hxv
      have hi2 : 2 * (i / 2) + 1 = i := by omega
      have hye := (hOdd (i / 2) (by omega)).1
      rw [hi2, ← hxv] at hye
      exact Finset.disjoint_left.1 pfxY.disjoint (hUy ▸ hsdU_in) hye
    · simp only [hodd, and_false, ↓reduceIte, propVars_atom, Finset.mem_singleton] at hxv
      simp [sdU, sdX] at hxv
  obtain ⟨L3, hg3, hmem3⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := mat) (pfx1 := pfxY)
    (L₁ := Ly) (fun _ h => h) hLy
    (by intro w hw; simp only [propVars_or, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hφY_vars hw
        · exact Finset.mem_union_left _ (hUy ▸ hsdU_in))
    hF_pos
  have hg4 := IndExtGrows.addForallRed (pfx0 := pfx0) (φ := mat) (pfx1 := pfxY) (L₁ := L3) false
    hmem3 (hUy ▸ hsdU_in)
    (by intro w hw; simp only [propVars_or, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hφY_vars hw
        · exact Finset.mem_union_left _ (hUy ▸ hsdU_in))
    hφY_noU
  have hsub_u0 : propSubstVar sdU (boolToProp false) (.or (φ.subst fX) (.atom sdU)) =
      .or (φ.subst fX) .falsum := by
    rw [propSubstVar_or, propSubstVar_of_not_mem hφY_not_u, propSubstVar_atom]
    simp [boolToProp_false]
  rw [hsub_u0] at hg4
  have hF_drop0_raw := hF [.or (φ.subst fX) .falsum] (φ.subst fX)
  change FregeBounded _ (.imp (.or (φ.subst fX) .falsum) (φ.subst fX)) _ _ at hF_drop0_raw
  have hF_drop0 := hF_drop0_raw.mp (FregeBounded.hyp List.mem_cons_self)
  obtain ⟨L5, hg5, hφY_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := mat) (pfx1 := pfxY)
    (L₁ := .or (φ.subst fX) .falsum :: L3)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
    (fun δ hδ => by
      rw [List.mem_singleton.1 hδ]
      intro w hw; simp only [propVars_or, propVars_falsum, Finset.union_empty] at hw
      exact hφY_vars hw)
    hφY_vars hF_drop0
  have hg_pos := (hg3.trans hg4).trans hg5
  -- Step 4: symmetrically substitute `x'_{2i} ↦ y_{2i}` in `¬φ(X') ∨ ¬u` under `u` and reduce `u`.
  let fX' : ℕ → Proposition ℕ := fun v =>
    if v % 2 = 0 ∧ 2 ≤ v ∧ ((v - 2) / 2) % 2 = 0 then .atom (y ((v - 2) / 2)) else .atom v
  have hsubX' := hS L5 (.atom sdU) fX' 1 φX' le_rfl
    (fun v => by dsimp only [fX']; split_ifs <;> simp) fun v hv => by
      obtain ⟨i, hi, rfl⟩ := hφX'_vars v hv
      have hmod0 : sdX' i % 2 = 0 := by simp [sdX']
      have hge2 : 2 ≤ sdX' i := by simp [sdX']
      have hdiv : (sdX' i - 2) / 2 = i := by simp [sdX']
      dsimp only [fX']; rw [hmod0, hdiv]
      by_cases hev : i % 2 = 0
      · simp only [true_and, hge2, hev, ↓reduceIte]
        have hi2 : 2 * (i / 2) = i := by omega
        right
        have := hg_pos.subset (hEven (i / 2) (by omega)).2.2
        rwa [hi2] at this
      · simp [hev]
  have h2' := h2 L5 φX' (.atom sdU) (φX'.subst fX')
  change FregeBounded L5 (.imp (.or (Proposition.neg φX') (Proposition.neg (.atom sdU)))
    (.imp (.imp (.atom sdU) (propIff φX' (φX'.subst fX')))
      (.or (Proposition.neg (φX'.subst fX')) (Proposition.neg (.atom sdU))))) _ _ at h2'
  have hΦ'u_mem : .or (Proposition.neg φX') (Proposition.neg (.atom sdU)) ∈ L5 :=
    hg_pos.subset (hgy.subset List.mem_cons_self)
  have hF_neg := (h2'.mp (FregeBounded.hyp hΦ'u_mem)).mp hsubX'
  have hφY'_vars : propVars (φX'.subst fX') ⊆ pfxY.allVars := by
    refine (propVars_subst_subset fX' φX').trans (Finset.biUnion_subset.2 fun v hv => ?_)
    obtain ⟨i, hi, rfl⟩ := hφX'_vars v hv
    have hmod0 : sdX' i % 2 = 0 := by simp [sdX']
    have hge2 : 2 ≤ sdX' i := by simp [sdX']
    have hdiv : (sdX' i - 2) / 2 = i := by simp [sdX']
    dsimp only [fX']; rw [hmod0, hdiv]
    by_cases hev : i % 2 = 0
    · simp only [true_and, hge2, hev, ↓reduceIte, propVars_atom, Finset.singleton_subset_iff]
      have hi2 : 2 * (i / 2) = i := by omega
      have := (hEven (i / 2) (by omega)).1
      rw [hi2] at this
      exact Finset.mem_union_right _ this
    · simp only [hev, and_false, ↓reduceIte, propVars_atom, Finset.singleton_subset_iff]
      exact (Finset.union_subset_union hg1.1.1 hg1.1.2.1) (hX_all i hi).2
  have hφY'_noU :
      ∀ x ∈ propVars (.or (Proposition.neg (φX'.subst fX')) (Proposition.neg (.atom sdU))),
        x ∈ pfxY.existVars → sdU ∉ pfxY.deps x := by
    intro x hx hxE
    simp only [propVars_or, propVars_neg, propVars_atom, Finset.mem_union,
      Finset.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.1 (propVars_subst_subset fX' φX' hx)
      obtain ⟨i, hi, rfl⟩ := hφX'_vars v hv
      have hmod0 : sdX' i % 2 = 0 := by simp [sdX']
      have hge2 : 2 ≤ sdX' i := by simp [sdX']
      have hdiv : (sdX' i - 2) / 2 = i := by simp [sdX']
      dsimp only [fX'] at hxv; rw [hmod0, hdiv] at hxv
      by_cases hev : i % 2 = 0
      · simp only [true_and, hge2, hev, ↓reduceIte, propVars_atom, Finset.mem_singleton] at hxv
        subst hxv
        have hi2 : 2 * (i / 2) = i := by omega
        have hdep := (hEven (i / 2) (by omega)).2.1
        rw [hi2] at hdep
        rw [hdep]; simp
      · simp only [hev, and_false, ↓reduceIte, propVars_atom, Finset.mem_singleton] at hxv
        subst hxv
        have hodd : 2 * (i / 2) + 1 = i := by omega
        have hU0 : sdX' i ∈ pfx0.univVars := by
          rw [← hodd]
          exact ((selectPrefix n).mem_univVars_iff _).2
            (List.mem_cons_of_mem _ (hbind_mem (i / 2) (by omega)).2.2.2)
        exact absurd (hUy ▸ hU0) (Finset.disjoint_right.1 pfxY.disjoint hxE)
    · exact absurd (hUy ▸ hsdU_in) (Finset.disjoint_right.1 pfxY.disjoint hxE)
  have hφY'_not_u : sdU ∉ propVars (φX'.subst fX') := by
    intro h
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.1 (propVars_subst_subset fX' φX' h)
    obtain ⟨i, hi, rfl⟩ := hφX'_vars v hv
    have hmod0 : sdX' i % 2 = 0 := by simp [sdX']
    have hge2 : 2 ≤ sdX' i := by simp [sdX']
    have hdiv : (sdX' i - 2) / 2 = i := by simp [sdX']
    dsimp only [fX'] at hxv; rw [hmod0, hdiv] at hxv
    by_cases hev : i % 2 = 0
    · simp only [true_and, hge2, hev, ↓reduceIte, propVars_atom, Finset.mem_singleton] at hxv
      have hi2 : 2 * (i / 2) = i := by omega
      have hye := (hEven (i / 2) (by omega)).1
      rw [hi2, ← hxv] at hye
      exact Finset.disjoint_left.1 pfxY.disjoint (hUy ▸ hsdU_in) hye
    · simp only [hev, and_false, ↓reduceIte, propVars_atom, Finset.mem_singleton] at hxv
      simp [sdU, sdX'] at hxv
  have hL5 := hg_pos.varsInPrefix hLy
  obtain ⟨L6, hg6, hmem6⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := mat) (pfx1 := pfxY)
    (L₁ := L5) (fun _ h => h) hL5
    (by intro w hw; simp only [propVars_or, propVars_neg, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hφY'_vars hw
        · exact Finset.mem_union_left _ (hUy ▸ hsdU_in))
    hF_neg
  have hg7 := IndExtGrows.addForallRed (pfx0 := pfx0) (φ := mat) (pfx1 := pfxY) (L₁ := L6) true
    hmem6 (hUy ▸ hsdU_in)
    (by intro w hw; simp only [propVars_or, propVars_neg, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hφY'_vars hw
        · exact Finset.mem_union_left _ (hUy ▸ hsdU_in))
    hφY'_noU
  have hsub_u1 : propSubstVar sdU (boolToProp true)
      (.or (Proposition.neg (φX'.subst fX')) (Proposition.neg (.atom sdU))) =
      .or (Proposition.neg (φX'.subst fX')) (Proposition.neg Proposition.verum) := by
    rw [propSubstVar_or, propSubstVar_neg, propSubstVar_of_not_mem hφY'_not_u,
      propSubstVar_neg, propSubstVar_atom]
    simp [boolToProp_true]
  rw [hsub_u1] at hg7
  have hF_drop1_raw :=
    hNV [.or (Proposition.neg (φX'.subst fX')) (Proposition.neg Proposition.verum)]
      (Proposition.neg (φX'.subst fX'))
  change FregeBounded _ (.imp (.or (Proposition.neg (φX'.subst fX'))
    (Proposition.neg Proposition.verum)) (Proposition.neg (φX'.subst fX'))) _ _ at hF_drop1_raw
  have hF_drop1 := hF_drop1_raw.mp (FregeBounded.hyp List.mem_cons_self)
  obtain ⟨L8, hg8, hφY'_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := mat) (pfx1 := pfxY)
    (L₁ := .or (Proposition.neg (φX'.subst fX')) (Proposition.neg Proposition.verum) :: L6)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
    (fun δ hδ => by
      rw [List.mem_singleton.1 hδ]
      intro w hw
      simp only [Proposition.neg, Proposition.verum, propVars_or, propVars_imp, propVars_bot,
        Finset.union_empty] at hw
      exact hφY'_vars hw)
    (by rw [propVars_neg]; exact hφY'_vars) hF_drop1
  have hg_neg := (hg6.trans hg7).trans hg8
  have hg_total := (hg1.trans hg_pos).trans hg_neg
  have hsz_φX' : propSize φX' ≤ propSize φ := by
    have := propSize_subst_le mirrorSub 1 (fun v => by dsimp only [mirrorSub]; split_ifs <;> simp)
      le_rfl φ
    simpa using this
  have hsz_φY : propSize (φ.subst fX) ≤ propSize φ := by
    have := propSize_subst_le fX 1 (fun v => by dsimp only [fX]; split_ifs <;> simp) le_rfl φ
    simpa using this
  have hsz_φY' : propSize (φX'.subst fX') ≤ propSize φ := by
    have h1 : propSize (φX'.subst fX') ≤ propSize φX' := by
      have := propSize_subst_le fX' 1 (fun v => by dsimp only [fX']; split_ifs <;> simp) le_rfl φX'
      simpa using this
    exact h1.trans hsz_φX'
  refine ⟨pfxY, L8, y, hg_total.mono ?_ ?_, ?_, ?_, ?_, hg_neg.subset hφY_mem, hφY'_mem⟩
  · dsimp only [k]; nlinarith
  · have hszP : 1 ≤ propSize φ := one_le_propSize φ
    have hB_ge : ∀ x, x ≤ B → x * (propSize φ + 1) ≤ B * (propSize φ + 1) :=
      fun x hx => Nat.mul_le_mul_right _ hx
    have h12 : 12 * (propSize φ + 1) ≤ B * (propSize φ + 1) := hB_ge 12 (by dsimp only [B]; omega)
    have h24 : 24 * (propSize φ + 1) ≤ B * (propSize φ + 1) := hB_ge 24 (by dsimp only [B]; omega)
    have hBS : BS * (propSize φ + 3) ≤ B * (propSize φ + 1) := by
      have h1 : propSize φ + 3 ≤ 4 * (propSize φ + 1) := by omega
      calc BS * (propSize φ + 3) ≤ BS * (4 * (propSize φ + 1)) := Nat.mul_le_mul_left _ h1
        _ = (4 * BS) * (propSize φ + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm BS 4]
        _ ≤ B * (propSize φ + 1) := hB_ge _ (by dsimp only [B]; omega)
    have hBS' : BS * (propSize φX' + 1) ≤ B * (propSize φ + 1) := by
      have h1 : BS * (propSize φX' + 1) ≤ BS * (propSize φ + 1) := Nat.mul_le_mul_left _ (by omega)
      exact h1.trans (hB_ge BS (by dsimp only [B]; omega))
    have hBU : max (4 * BU + 20) 40 ≤ B * (propSize φ + 1) := by
      have h1 : 4 * BU + 40 ≤ B := by dsimp only [B]; omega
      have h2 : B ≤ B * (propSize φ + 1) := Nat.le_mul_of_pos_right B (by omega)
      omega
    have hB1' : max (propSize φ) (max 1 (propSize (φ.subst fX))) * B1 ≤ B * (propSize φ + 1) := by
      have h1 : max (propSize φ) (max 1 (propSize (φ.subst fX))) ≤ propSize φ + 1 :=
        max_le (by omega) (max_le (by omega) (by omega))
      calc _ ≤ (propSize φ + 1) * B1 := Nat.mul_le_mul_right B1 h1
        _ = B1 * (propSize φ + 1) := Nat.mul_comm _ _
        _ ≤ B * (propSize φ + 1) := hB_ge B1 (by dsimp only [B]; omega)
    have hB2' : max (propSize φX') (max 1 (propSize (φX'.subst fX'))) * B2 ≤
        B * (propSize φ + 1) := by
      have h1 : max (propSize φX') (max 1 (propSize (φX'.subst fX'))) ≤ propSize φ + 1 :=
        max_le (by omega) (max_le (by omega) (by omega))
      calc _ ≤ (propSize φ + 1) * B2 := Nat.mul_le_mul_right B2 h1
        _ = B2 * (propSize φ + 1) := Nat.mul_comm _ _
        _ ≤ B * (propSize φ + 1) := hB_ge B2 (by dsimp only [B]; omega)
    have hBF' : propSize (φ.subst fX) * BF ≤ B * (propSize φ + 1) := by
      calc _ ≤ (propSize φ + 1) * BF := Nat.mul_le_mul_right BF (by omega)
        _ = BF * (propSize φ + 1) := Nat.mul_comm _ _
        _ ≤ B * (propSize φ + 1) := hB_ge BF (by dsimp only [B]; omega)
    have hBNV' : (propSize (φX'.subst fX') + 1 + 1) * BNV ≤ B * (propSize φ + 1) := by
      have h1 : propSize (φX'.subst fX') + 1 + 1 ≤ 2 * (propSize φ + 1) := by omega
      calc _ ≤ (2 * (propSize φ + 1)) * BNV := Nat.mul_le_mul_right BNV h1
        _ = (2 * BNV) * (propSize φ + 1) := by rw [Nat.mul_right_comm]
        _ ≤ B * (propSize φ + 1) := hB_ge _ (by dsimp only [B]; omega)
    simp only [Proposition.neg, Proposition.verum, propIff_eq_and_imp, propSize_or, propSize_atom,
      propSize_falsum, propSize_bot, propSize_imp, propSize_and, one_mul]
    refine max_le (max_le (max_le (max_le (by omega) (by omega)) hBU) ?_) ?_
    · refine max_le (max_le ?_ (by omega)) ?_
      · refine max_le (max_le (max_le (max_le hB1' (by omega)) (by omega)) hBS) (by omega)
      · refine max_le (max_le hBF' (by omega)) (by omega)
    · refine max_le (max_le ?_ (by omega)) ?_
      · refine max_le (max_le (max_le (max_le hB2' (by omega)) (by omega)) hBS') (by omega)
      · refine max_le (max_le hBNV' (by omega)) (by omega)
  · intro i hi
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · obtain ⟨he1, he2, _⟩ := hEven m (by omega)
      exact ⟨he1, by rw [he2]; simp⟩
    · obtain ⟨ho1, ho2, _⟩ := hOdd m (by omega)
      exact ⟨ho1, by rw [ho2]; simp⟩
  · intro i hi; exact (hOdd i hi).2.1
  · intro i hi; exact (hEven i hi).2.1

end Papers.arxiv_2505_20069
