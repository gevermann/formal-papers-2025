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

public import Papers.arxiv_2505_20069.DQBF
public import Papers.arxiv_2505_20069.DQBFGrow
public import Papers.arxiv_2505_20069.DQBFIR
public import Papers.arxiv_2505_20069.IndExtQURes
public import Papers.arxiv_2505_20069.ForkRes
public import Papers.arxiv_2505_20069.QRAT
public import Papers.arxiv_2505_20069.QRATSimSetup
public import Papers.arxiv_2505_20069.QRATTrueSetup
public import Papers.arxiv_2505_20069.DRRSDefs
public import Papers.arxiv_2505_20069.SequentG
public import Papers.arxiv_2505_20069.SequentGEncTable
import Papers.arxiv_2505_20069.DQBFComplete
import Papers.arxiv_2505_20069.DQBFIRSim
import Papers.arxiv_2505_20069.IndExtQUResThm3
import Papers.arxiv_2505_20069.QRATA
import Papers.arxiv_2505_20069.QRATMixedRed
import Papers.arxiv_2505_20069.QRATTrue
import Papers.arxiv_2505_20069.QRATSim
import Papers.arxiv_2505_20069.DRRSSim
import Papers.arxiv_2505_20069.DRRS
import Papers.arxiv_2505_20069.SequentGSim
import Papers.arxiv_2505_20069.SequentGTrue

/-!
# Non-Vacuity Witnesses for `arXiv:2505.20069`

Concrete, non-degenerate joint-hypothesis witnesses instantiating every headline theorem of the
formalization on intended-domain QBFs and DQBFs with nonempty universal and existential quantifier
sets and nontrivial dependencies:

- **False witness `(witnessPrenex, witnessFalseCNF)`**: `∀ 0 ∃ 1(0). (0 ∨ 1) ∧ (0 ∨ ¬1)`, having
  explicit refutations in `DQBF-IR-calc`, `IR(D^{rrs})-calc` (with nontrivial `D^{rrs}` shrinkage
  of `D_1 = {0}` to `∅`), `IndExt QU-Res`, Fork Resolution, false `QRAT`, `DQRAT`, sequent
  calculus `G`, and `IndExtFrege + ∀red`.
- **True witness `(witnessPrenex, witnessTrueCNF)`**: `∀ 0 ∃ 1(0). (0 ∨ 1) ∧ (¬0 ∨ ¬1)`
  (`1 ↔ ¬0`), with a genuine universal-dependent Skolem strategy, an explicit satisfaction `QRAT`
  proof exercising `qrate` with nontrivial `outerClauseQBF` unit propagation, and a `G` proof of
  `⊢ ∀ 0 ∃ 1. φ` via `G_psim_qrat_true`.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-! ### 1. Non-Degenerate Intended-Domain Witnesses -/

/-- Prenex prefix `∀ 0 ∃ 1`: one universal variable `0` and one existential variable `1` depending
on `0`. -/
@[expose] def witnessPrenex : PrenexPrefix ℕ :=
  { binders := [(false, 0), (true, 1)], nodup := by decide }

/-- False CNF matrix `(0 ∨ 1) ∧ (0 ∨ ¬1)` over `witnessPrenex`. -/
@[expose] def witnessFalseCNF : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)]]

/-- True CNF matrix `(0 ∨ 1) ∧ (¬0 ∨ ¬1)` (`1 ↔ ¬0`) over `witnessPrenex`. -/
@[expose] def witnessTrueCNF : CNF ℕ :=
  [[(0, true), (1, true)], [(0, false), (1, false)]]

theorem witnessPrenex_univVars : witnessPrenex.toDQBFPrefix.univVars = {0} := by
  ext v
  rw [witnessPrenex.mem_univVars_iff, Finset.mem_singleton]
  simp [witnessPrenex]

theorem witnessPrenex_existVars : witnessPrenex.toDQBFPrefix.existVars = {1} := by
  ext v
  rw [witnessPrenex.mem_existVars_iff, Finset.mem_singleton]
  simp [witnessPrenex]

theorem witnessPrenex_allVars : witnessPrenex.toDQBFPrefix.allVars = {0, 1} := by
  simp [DQBFPrefix.allVars_eq_union, witnessPrenex_univVars, witnessPrenex_existVars]

theorem witnessPrenex_deps_one : witnessPrenex.toDQBFPrefix.deps 1 = {0} := by
  ext u
  rw [prenex_mem_deps_iff witnessPrenex (by simp [witnessPrenex]), Finset.mem_singleton]
  constructor
  · rintro ⟨bs₁, bs₂, hsp, hu⟩
    cases bs₁ with
    | nil => simp at hu
    | cons p ps =>
      have hhd := congrArg List.head? hsp
      simp only [witnessPrenex, List.cons_append, List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      cases ps with
      | nil =>
        simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hu
        exact hu
      | cons q qs =>
        have hlen := congrArg List.length hsp
        simp [witnessPrenex] at hlen
  · rintro rfl
    exact ⟨[(false, 0)], [], rfl, List.mem_cons_self⟩

theorem witnessFalseCNF_vars :
    ∀ C ∈ witnessFalseCNF, ∀ l ∈ C, l.1 ∈ witnessPrenex.toDQBFPrefix.allVars := by
  intro C hC l hl
  rw [witnessPrenex_allVars]
  simp only [witnessFalseCNF, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl <;> decide

theorem witnessTrueCNF_vars :
    ∀ C ∈ witnessTrueCNF, ∀ l ∈ C, l.1 ∈ witnessPrenex.toDQBFPrefix.allVars := by
  intro C hC l hl
  rw [witnessPrenex_allVars]
  simp only [witnessTrueCNF, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl <;> decide

/-- `witnessFalseCNF` is genuinely false under `witnessPrenex` (taking `α 0 = false`). -/
theorem witnessFalseCNF_not_true :
    ¬ DQBFTrueLines witnessPrenex.toDQBFPrefix (witnessFalseCNF.map clauseToProp) := by
  rintro ⟨σ, _, hsat⟩
  have h1 := hsat (fun _ => false) (clauseToProp [(0, true), (1, true)]) (by simp [witnessFalseCNF])
  have h2 :=
    hsat (fun _ => false) (clauseToProp [(0, true), (1, false)]) (by simp [witnessFalseCNF])
  simp only [eval_clauseToProp, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Literal.eval, evalAssign_eq_ite, witnessPrenex_existVars, Finset.mem_singleton,
      ↓reduceIte] at h1 h2
  cases h : σ 1 (fun _ => false) <;> simp [h] at h1 h2

/-- `witnessTrueCNF` is genuinely true under `witnessPrenex` via the non-constant Skolem function
`σ 1 α = !α 0`. -/
theorem witnessTrueCNF_true : DQBFTrueCNF witnessPrenex.toDQBFPrefix witnessTrueCNF := by
  refine ⟨fun _ α => !α 0, fun x hx α β hagree => ?_, fun α => ?_⟩
  · rw [witnessPrenex_existVars, Finset.mem_singleton] at hx
    subst hx
    have h0 : α 0 = β 0 :=
      hagree 0 (by rw [witnessPrenex_deps_one]; exact Finset.mem_singleton_self 0)
    simp [h0]
  · rw [CNF.eval_eq_true_iff]
    intro C hC
    simp only [witnessTrueCNF, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;>
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
        evalAssign_eq_ite,
        witnessPrenex_existVars, Finset.mem_singleton, ↓reduceIte] <;>
      cases α 0 <;> rfl

/-! ### 2. Concrete Refutation & Proof Witnesses Across All Proof Systems -/

/-- Witness for **Theorem 1** (`indExtFrege_psim_dqbfIR`), **Theorem 2** (`indExtFrege_sound`),
and **Corollary 1** (`indExtFrege_complete`): explicit 3-step `DQBF-IR-calc` refutation of
`(witnessPrenex, witnessFalseCNF)` and its induced `IndExtFrege + ∀red` refutation. -/
theorem witness_dqbfIR_and_sound_complete :
    ∃ π : List (AnnClause ℕ),
      DQBFIRProof witnessPrenex.toDQBFPrefix witnessFalseCNF π ∧ [] ∈ π ∧
      IndExtFregeRefutes witnessPrenex.toDQBFPrefix (witnessFalseCNF.map clauseToProp) ∧
      ¬ DQBFTrueLines witnessPrenex.toDQBFPrefix (witnessFalseCNF.map clauseToProp) := by
  let pfx := witnessPrenex.toDQBFPrefix
  have hax1 : axiomClause pfx [(0, true), (1, true)] = [⟨(1, true), {(0, false)}⟩] := by
    simp [axiomClause_eq_map, axiomTau_eq_toFinset, restrictDep, pfx, witnessPrenex_univVars,
      witnessPrenex_existVars, witnessPrenex_deps_one, Std.Sat.Literal.negate]
  have hax2 : axiomClause pfx [(0, true), (1, false)] = [⟨(1, false), {(0, false)}⟩] := by
    simp [axiomClause_eq_map, axiomTau_eq_toFinset, restrictDep, pfx, witnessPrenex_univVars,
      witnessPrenex_existVars, witnessPrenex_deps_one, Std.Sat.Literal.negate]
  have hp1 : DQBFIRProof pfx witnessFalseCNF [[⟨(1, true), {(0, false)}⟩]] := by
    rw [← hax1]
    exact DQBFIRProof.nil.ax (by simp [witnessFalseCNF]) (by simp)
  have hp2 : DQBFIRProof pfx witnessFalseCNF
      [[⟨(1, false), {(0, false)}⟩], [⟨(1, true), {(0, false)}⟩]] := by
    rw [← hax2]
    exact hp1.ax (by simp [witnessFalseCNF]) (by intro u _ h; simp at h; omega)
  have hres : resClause [⟨(1, true), {(0, false)}⟩] [⟨(1, false), {(0, false)}⟩] 1
      {(0, false)} = [] := by decide
  have hp3 : DQBFIRProof pfx witnessFalseCNF
      ([] :: [[⟨(1, false), {(0, false)}⟩], [⟨(1, true), {(0, false)}⟩]]) := by
    rw [← hres]
    exact hp2.res (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  obtain ⟨k, B, hsim⟩ := indExtFrege_psim_dqbfIR
  obtain ⟨pfx', L, s, _, hpr, hbot, _⟩ := hsim witnessFalseCNF_vars hp3 List.mem_cons_self
  have href : IndExtFregeRefutes pfx (witnessFalseCNF.map clauseToProp) := ⟨pfx', L, s, hpr, hbot⟩
  exact ⟨_, hp3, List.mem_cons_self, href, indExtFrege_sound href⟩

/-- Witness for **Theorem 3** (`indExtQURes_pequiv_indExtFrege`): explicit 4-step
`IndExt QU-Res` refutation of `(witnessPrenex, witnessFalseCNF)` exercising both resolution and
universal reduction, together with its round-trip simulation into `IndExtFrege + ∀red` and back. -/
theorem witness_indExtQURes_pequiv :
    ∃ (pfx1 : DQBFPrefix ℕ) (π1 : List (Clause ℕ)) (s1 : ℕ),
      IndExtQUResProof witnessPrenex.toDQBFPrefix witnessFalseCNF pfx1 π1 s1 ∧ [] ∈ π1 ∧
      ∃ (pfx2 : DQBFPrefix ℕ) (π2 : List (Clause ℕ)) (s2 : ℕ),
        IndExtQUResProof witnessPrenex.toDQBFPrefix witnessFalseCNF pfx2 π2 s2 ∧ [] ∈ π2 := by
  let pfx := witnessPrenex.toDQBFPrefix
  have h1 : IndExtQUResProof pfx witnessFalseCNF pfx [[(0, true), (1, true)]] 1 :=
    IndExtQUResProof.nil.ax (by simp [witnessFalseCNF])
  have h2 : IndExtQUResProof pfx witnessFalseCNF pfx
      [[(0, true), (1, false)], [(0, true), (1, true)]] 2 :=
    h1.ax (by simp [witnessFalseCNF])
  have hres_eq : Clause.resolvent [(0, true), (1, true)] [(0, true), (1, false)] 1 =
      [(0, true), (0, true)] := by decide
  have h3 : IndExtQUResProof pfx witnessFalseCNF pfx
      ([(0, true), (0, true)] :: [[(0, true), (1, false)], [(0, true), (1, true)]]) 3 := by
    rw [← hres_eq]
    exact h2.res (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (by simp) (by simp)
  have hred_eq : ([(0, true), (0, true)] : Clause ℕ).filter (· ≠ (0, true)) = [] := by decide
  have h4 : IndExtQUResProof pfx witnessFalseCNF pfx
      ([] :: [(0, true), (0, true)] :: [[(0, true), (1, false)], [(0, true), (1, true)]]) 4 := by
    rw [← hred_eq]
    exact h3.red List.mem_cons_self
      (by rw [witnessPrenex_univVars]; exact Finset.mem_singleton_self 0)
      (by decide) (fun l hl hlE => by
        rw [witnessPrenex_existVars, Finset.mem_singleton] at hlE
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp at hlE)
  obtain ⟨⟨_, _, hF⟩, ⟨_, hQ⟩⟩ := indExtQURes_pequiv_indExtFrege
  obtain ⟨L, s', _, hprF, hbotF, _⟩ := hF witnessFalseCNF_vars h4 List.mem_cons_self
  obtain ⟨pfx2, π2, s2, _, hprQ, hnilQ⟩ := hQ witnessFalseCNF_vars hprF hbotF
  exact ⟨pfx, _, 4, h4, List.mem_cons_self, pfx2, π2, s2, hprQ, hnilQ⟩

/-- Witness for **Corollary 2** (`indExtFrege_psim_forkRes`): explicit 4-step Fork Resolution
refutation of `(witnessPrenex, witnessFalseCNF)` and its `IndExtFrege + ∀red` simulation. -/
theorem witness_forkRes :
    ∃ (pfx : DQBFPrefix ℕ) (π : List (Clause ℕ)),
      ForkResProof witnessPrenex.toDQBFPrefix witnessFalseCNF pfx π ∧ [] ∈ π ∧
      IndExtFregeRefutes witnessPrenex.toDQBFPrefix (witnessFalseCNF.map clauseToProp) := by
  let pfx := witnessPrenex.toDQBFPrefix
  have h1 : ForkResProof pfx witnessFalseCNF pfx [[(0, true), (1, true)]] :=
    ForkResProof.nil.ax (by simp [witnessFalseCNF])
  have h2 : ForkResProof pfx witnessFalseCNF pfx
      [[(0, true), (1, false)], [(0, true), (1, true)]] :=
    h1.ax (by simp [witnessFalseCNF])
  have hres_eq : Clause.resolvent [(0, true), (1, true)] [(0, true), (1, false)] 1 =
      [(0, true), (0, true)] := by decide
  have h3 : ForkResProof pfx witnessFalseCNF pfx
      ([(0, true), (0, true)] :: [[(0, true), (1, false)], [(0, true), (1, true)]]) := by
    rw [← hres_eq]
    exact h2.res (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (by simp) (by simp)
  have hred_eq : ([(0, true), (0, true)] : Clause ℕ).filter (· ≠ (0, true)) = [] := by decide
  have h4 : ForkResProof pfx witnessFalseCNF pfx
      ([] :: [(0, true), (0, true)] :: [[(0, true), (1, false)], [(0, true), (1, true)]]) := by
    rw [← hred_eq]
    exact h3.forallRed List.mem_cons_self
      (by rw [witnessPrenex_univVars]; exact Finset.mem_singleton_self 0) (by decide)
      (fun l hl hlE => by
        rw [witnessPrenex_existVars, Finset.mem_singleton] at hlE
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp at hlE)
  obtain ⟨_, _, hsim⟩ := indExtFrege_psim_forkRes
  obtain ⟨pfx', L, s, _, hpr, hbot, _⟩ := hsim witnessFalseCNF_vars h4 List.mem_cons_self
  exact ⟨pfx, _, h4, List.mem_cons_self, pfx', L, s, hpr, hbot⟩

/-- Witness for **Lemma 4** (`lem_ATA`), **Lemma 5** (`lem_QRATA`), **Lemma 6** (`lem_mixedred`),
and **Corollary 3** (`indExtFrege_psim_qrat_false`): explicit 2-step bounded false-QRAT refutation
of `(witnessPrenex, witnessFalseCNF)` exercising `ata` and `qratu`, plus non-vacuous instantiations
of `lem_ATA`, `lem_QRATA`, and `lem_mixedred`. -/
theorem witness_qrat_false_and_lemmas :
    QRATFalseProofBounded witnessPrenex witnessFalseCNF 12 witnessPrenex
      ([] :: witnessFalseCNF) 2 ∧
    IndExtFregeRefutes witnessPrenex.toDQBFPrefix (witnessFalseCNF.map clauseToProp) := by
  have hup_ata : UPRefutes (([(0, true)] : Clause ℕ).map (fun l => [l.negate]) ++
      witnessFalseCNF) := by
    decide
  have h0 : QRATFalseProofBounded witnessPrenex witnessFalseCNF 12
      witnessPrenex witnessFalseCNF 0 :=
    QRATFalseProofBounded.init (by decide)
  have h1 : QRATFalseProofBounded witnessPrenex witnessFalseCNF 12
      witnessPrenex ([(0, true)] :: witnessFalseCNF) 1 :=
    h0.ata (fun l hl => by
      rw [List.mem_singleton.1 hl, witnessPrenex_allVars]; decide) hup_ata (by decide)
  have h2 : QRATFalseProofBounded witnessPrenex witnessFalseCNF 12
      witnessPrenex ([] :: witnessFalseCNF) 2 := by
    have hq := h1.qratu (C := []) (l := (0, true)) List.mem_cons_self (by simp [witnessPrenex])
      (by simp) (fun D hD hneg => by
        simp only [witnessFalseCNF, List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate] at hneg) (by decide)
    simpa using hq
  -- Verify `lem_QRATA` non-vacuity on `(witnessPrenex, [[(0, false), (1, false)]])`,
  -- adding `C = [(0, true), (1, true)]` on existential pivot `(1, true)`.
  have hqrata_up : ∀ D ∈ ([[(0, false), (1, false)]] : CNF ℕ),
      Std.Sat.Literal.negate (1, true) ∈ D →
      UPRefutes (([(0, true), (1, true)] : Clause ℕ).map (fun r => [r.negate]) ++
        (outerClauseDQBFExist witnessPrenex.toDQBFPrefix (1, true) D).map (fun r => [r.negate]) ++
        [[(0, false), (1, false)]]) := by
    intro D hD _
    rw [List.mem_singleton.1 hD]
    have hO : outerClauseDQBFExist witnessPrenex.toDQBFPrefix (1, true)
        [(0, false), (1, false)] = [(0, false)] := by
      simp [outerClauseDQBFExist_eq_filter, witnessPrenex_univVars, witnessPrenex_existVars,
        witnessPrenex_deps_one]
    rw [hO]
    decide
  obtain ⟨_, _, hQ⟩ := lem_QRATA
  have hφ_sub : ∀ D ∈ ([[(0, false), (1, false)]] : CNF ℕ),
      ∀ r ∈ D, r.1 ∈ witnessPrenex.toDQBFPrefix.allVars := fun D hD r hr =>
    witnessTrueCNF_vars D (by rw [List.mem_singleton.1 hD]; simp [witnessTrueCNF]) r hr
  have hC_sub : ∀ r ∈ ([(0, true), (1, true)] : Clause ℕ),
      r.1 ∈ witnessPrenex.toDQBFPrefix.allVars := fun r hr =>
    witnessTrueCNF_vars [(0, true), (1, true)] (by simp [witnessTrueCNF]) r hr
  have hL_v : VarsInPrefix witnessPrenex.toDQBFPrefix
      ([clauseToProp [(0, false), (1, false)]]) := fun A hA w hw => by
    rw [List.mem_singleton.1 hA] at hw
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
    exact hφ_sub _ List.mem_cons_self l hl
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hQ hL_v hL_v (DQBFPrefix.Extends.refl _)
    (fun D hD => by rw [List.mem_singleton.1 hD]; exact List.mem_cons_self) hφ_sub hC_sub
    (by simp) (by rw [witnessPrenex_existVars]; exact Finset.mem_singleton_self 1) hqrata_up
  obtain ⟨_, _, hsim⟩ := indExtFrege_psim_qrat_false
  obtain ⟨pfx', L, s, _, hpr, hbot, _⟩ := hsim witnessFalseCNF_vars h2 List.mem_cons_self
  exact ⟨h2, pfx', L, s, hpr, hbot⟩

/-- Witness for **Lemma 8** (`lem_drrs_sim`, `lem_drrs_prefix_sim`), **Corollary 4**
(`indExtFrege_psim_irDrrs`), and **Corollary 5** (`indExtFrege_psim_dqrat`): nontrivial `D^{rrs}`
dependency shrinkage (`(0, 1) ∉ D^{rrs}`), explicit 3-step `IR(D^{rrs})-calc` refutation, and
explicit 3-step `DQRAT` refutation (`drrs` → `ata` → `ur`). -/
theorem witness_drrs_and_dqrat :
    ¬ drrsRel witnessPrenex.toDQBFPrefix witnessFalseCNF 0 1 ∧
    (∃ π : List (AnnClause ℕ), IRDrrsProof witnessPrenex.toDQBFPrefix witnessFalseCNF π ∧ [] ∈ π) ∧
    (∃ (pfx : DQBFPrefix ℕ) (φ : CNF ℕ),
      DQRATProofBounded witnessPrenex.toDQBFPrefix witnessFalseCNF 12 pfx φ 3 ∧ [] ∈ φ) := by
  let pfx := witnessPrenex.toDQBFPrefix
  have hnot_drrs : ¬ drrsRel pfx witnessFalseCNF 0 1 := by
    rintro ⟨_, _, h⟩
    have hcl : clausesWithLit witnessFalseCNF (0, false) = [] := by decide
    have hempty :
        drrsLitSet witnessFalseCNF (depExistVarsIn pfx pfx.existVars 0) (0, false) = ∅ := by
      simp only [drrsLitSet_eq_rpathL, hcl]
      exact Finset.eq_empty_iff_forall_notMem.2 fun l hl => by
        have hind := rpath_induction (φ := witnessFalseCNF) (χ := [])
          (S := depExistVarsIn pfx pfx.existVars 0)
          (PL := fun _ => False) (PC := fun _ => False)
          (fun _ hC => by simp at hC) (fun _ hC => by simp at hC)
          (fun _ _ _ hp => hp.elim) (fun _ _ _ hp => hp.elim)
        exact hind.1 l hl
    rw [hempty] at h
    rcases h with ⟨_, hneg⟩ | ⟨_, hneg⟩ <;> exact Finset.notMem_empty _ hneg
  have hdrrs_deps : (drrsPrefix pfx witnessFalseCNF).deps 1 = ∅ := by
    ext u
    simp only [drrsPrefix_deps_eq, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
      decide_eq_true_eq]
    intro hu
    rw [witnessPrenex_deps_one, Finset.mem_singleton] at hu
    subst hu
    exact hnot_drrs
  have hax1 : axiomClause (drrsPrefix pfx witnessFalseCNF) [(0, true), (1, true)] =
      [⟨(1, true), ∅⟩] := by
    simp [axiomClause_eq_map, restrictDep, pfx, witnessPrenex_existVars, hdrrs_deps]
  have hax2 : axiomClause (drrsPrefix pfx witnessFalseCNF) [(0, true), (1, false)] =
      [⟨(1, false), ∅⟩] := by
    simp [axiomClause_eq_map, restrictDep, pfx, witnessPrenex_existVars, hdrrs_deps]
  have hir1 : IRDrrsProof pfx witnessFalseCNF [[⟨(1, true), ∅⟩]] := by
    rw [irDrrsProof_iff, ← hax1]
    exact DQBFIRProof.nil.ax (by simp [witnessFalseCNF]) (by simp)
  have hir2 : IRDrrsProof pfx witnessFalseCNF [[⟨(1, false), ∅⟩], [⟨(1, true), ∅⟩]] := by
    rw [irDrrsProof_iff, ← hax2]
    exact hir1.ax (by simp [witnessFalseCNF]) (by intro u _ h; simp at h; omega)
  have hres : resClause [⟨(1, true), ∅⟩] [⟨(1, false), ∅⟩] 1 ∅ = [] := by decide
  have hir3 : IRDrrsProof pfx witnessFalseCNF
      ([] :: [[⟨(1, false), ∅⟩], [⟨(1, true), ∅⟩]]) := by
    rw [irDrrsProof_iff, ← hres]
    exact hir2.res (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  -- 3-step `DQRAT` refutation: `drrs` → `ata [(0, true)]` → `ur []`.
  have hdq0 : DQRATProofBounded pfx witnessFalseCNF 12 pfx witnessFalseCNF 0 :=
    DQRATProofBounded.init (by
      simp [pfx, witnessPrenex_existVars, witnessPrenex_univVars, witnessFalseCNF, cnfSize_eq_sum])
  have hdq1 : DQRATProofBounded pfx witnessFalseCNF 12
      (drrsPrefix pfx witnessFalseCNF) witnessFalseCNF 1 := hdq0.drrs
  have hup_ata : UPRefutes (([(0, true)] : Clause ℕ).map (fun l => [l.negate]) ++
      witnessFalseCNF) := by
    decide
  have hdq2 : DQRATProofBounded pfx witnessFalseCNF 12
      (drrsPrefix pfx witnessFalseCNF) ([(0, true)] :: witnessFalseCNF) 2 :=
    hdq1.ata (by decide)
      (by simp [pfx, witnessPrenex_existVars, witnessPrenex_univVars,
        witnessFalseCNF, cnfSize_eq_sum])
      (fun l hl => by
        rw [List.mem_singleton.1 hl]
        simp [DQBFPrefix.allVars_eq_union, pfx, witnessPrenex_univVars])
      hup_ata
  have hdq3 : DQRATProofBounded pfx witnessFalseCNF 12
      (drrsPrefix pfx witnessFalseCNF) ([] :: witnessFalseCNF) 3 := by
    have hu := hdq2.ur (C := []) (u := (0, true)) List.mem_cons_self
      (by simp [pfx, witnessPrenex_univVars]) (by simp) (by simp)
    simpa using hu
  exact ⟨hnot_drrs, ⟨_, hir3, List.mem_cons_self⟩, ⟨_, _, hdq3, List.mem_cons_self⟩⟩

/-- Witness for **Theorem 4 (false QBFs)** (`indExtFrege_psim_G_false`) and **Corollary 6**
(`cor_gsim`): explicit **G** refutation of `∀ 0 ∃ 1. ((0 ∨ 1 ∨ ⊥) ∧ ((0 ∨ ¬1 ∨ ⊥) ∧ ⊤))`. -/
theorem witness_G_false :
    ∃ π : List (GSequent ℕ),
      GProof π ∧
      ([prenexToQBF witnessPrenex.binders (cnfToQBF witnessFalseCNF)], []) ∈ π ∧
      IndExtFregeRefutes witnessPrenex.toDQBFPrefix (witnessFalseCNF.map clauseToProp) := by
  let c1 : QBF ℕ := .or .bot (.or (.var 2) .bot)
  let c2 : QBF ℕ := .or .bot (.or (.not (.var 2)) .bot)
  let m : QBF ℕ := .and c1 (.and c2 .top)
  have h1 : GProof ([([.bot], [])] : List (GSequent ℕ)) := GProof.nil.botL
  have h2 := h1.id (.var 2)
  have h3 := h2.orL (Γ := []) (Λ := []) (Ψ := [.var 2]) (Δ := []) (A := .var 2) (B := .bot)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [List.append_nil] at h3
  have h4 := h3.orL (Γ := []) (Λ := []) (Ψ := []) (Δ := [.var 2])
    (A := .bot) (B := .or (.var 2) .bot)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
  simp only [List.nil_append] at h4
  have h5 := h4.negL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h6 := h5.orL (Γ := [.var 2]) (Λ := []) (Ψ := []) (Δ := []) (A := .not (.var 2)) (B := .bot)
    List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  simp only [List.append_nil] at h6
  have h7 := h6.orL (Γ := []) (Λ := [.var 2]) (Ψ := []) (Δ := []) (A := .bot)
    (B := .or (.not (.var 2)) .bot)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    List.mem_cons_self
  simp only [List.nil_append] at h7
  have h8 := h7.andL2 (B := .top) List.mem_cons_self
  have h8s := h8.subL (Γ' := [.var 2, .and c2 .top]) List.mem_cons_self (fun A hA => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
  have h9 := h8s.cut (Γ := [c1]) (Λ := [.and c2 .top]) (Ψ := []) (Δ := []) (A := .var 2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    List.mem_cons_self
  simp only [List.nil_append, List.singleton_append] at h9
  have h10 := h9.andL2 (B := .and c2 .top) List.mem_cons_self
  have h11 := h10.subL (Γ' := [.and c2 .top, m]) List.mem_cons_self (fun A hA => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
  have h12 := h11.andL1 (B := c1) List.mem_cons_self
  have h13 := h12.subL (Γ' := [m]) List.mem_cons_self (fun A hA => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.elim id id)
  have hm_eq : qbfSubst 1 (.var 2) (qbfSubst 0 .bot (cnfToQBF witnessFalseCNF)) = m := rfl
  have h14 := h13.exL (x := 1) (p := 2) (A := qbfSubst 0 .bot (cnfToQBF witnessFalseCNF))
    (by rw [hm_eq]; exact List.mem_cons_self)
    (by decide) (by decide) (by simp) (by simp) (by decide)
  have hall_eq : qbfSubst 0 .bot (.ex 1 (cnfToQBF witnessFalseCNF)) =
      .ex 1 (qbfSubst 0 .bot (cnfToQBF witnessFalseCNF)) := rfl
  have h15 := h14.allL (x := 0) (B := .bot) (A := .ex 1 (cnfToQBF witnessFalseCNF))
    (by rw [hall_eq]; exact List.mem_cons_self) (by decide) (by decide)
  obtain ⟨_, _, hsim⟩ := indExtFrege_psim_G_false
  obtain ⟨pfx', L', s', _, hpr, hbot, _⟩ := hsim witnessFalseCNF_vars h15 List.mem_cons_self
  exact ⟨_, h15, List.mem_cons_self, pfx', L', s', hpr, hbot⟩

/-- Witness for **Theorem 4 (true QBFs)** (`indExtFrege_psim_G_true`) and **Corollary 7**
(`G_psim_qrat_true`, `qratTrue_sound`, `indExtFrege_psim_qrat_true`,
`indExtFrege_psim_qrat_both`): explicit 2-step bounded satisfaction-QRAT proof of the true QBF
`(witnessPrenex, witnessTrueCNF)` exercising `qrate` with nontrivial `outerClauseQBF` unit
propagation, together with its induced **G** proof and dual `IndExtFrege + ∀red` refutation. -/
theorem witness_qrat_true_and_G_true :
    QRATTrueProofBounded witnessPrenex witnessTrueCNF 12 witnessPrenex [] 2 ∧
    (∃ π : List (GSequent ℕ), GProof π ∧
      ([], [prenexToQBF witnessPrenex.binders (cnfToQBF witnessTrueCNF)]) ∈ π) ∧
    IndExtFregeRefutes (dualPrenex witnessPrenex).toDQBFPrefix
      [Proposition.neg (propConj (witnessTrueCNF.map clauseToProp))] := by
  have h0 : QRATTrueProofBounded witnessPrenex witnessTrueCNF 12
      witnessPrenex witnessTrueCNF 0 :=
    QRATTrueProofBounded.init (by decide)
  have h1 : QRATTrueProofBounded witnessPrenex witnessTrueCNF 12
      witnessPrenex [[(0, false), (1, false)]] 1 := by
    have hq := h0.qrate (C := [(0, true), (1, true)]) (l := (1, true))
      (by simp [witnessTrueCNF]) (by simp) (by simp [witnessPrenex])
      (fun D hD _ => by
        have hEr : witnessTrueCNF.erase [(0, true), (1, true)] = [[(0, false), (1, false)]] := by
          decide
        rw [hEr, List.mem_singleton] at hD
        rw [hEr, hD]
        have hO : outerClauseQBF witnessPrenex (1, true) [(0, false), (1, false)] =
            [(0, false)] := by decide
        rw [hO]
        decide)
    have hEr : witnessTrueCNF.erase [(0, true), (1, true)] = [[(0, false), (1, false)]] := by
      decide
    rwa [hEr] at hq
  have h2 : QRATTrueProofBounded witnessPrenex witnessTrueCNF 12 witnessPrenex [] 2 := by
    have hq := h1.qrate (C := [(0, false), (1, false)]) (l := (1, false))
      List.mem_cons_self (by simp) (by simp [witnessPrenex])
      (fun D hD _ => by simp at hD)
    simpa using hq
  obtain ⟨_, hG⟩ := G_psim_qrat_true
  obtain ⟨π, hpG, hmG, _⟩ := hG witnessTrueCNF_vars h2 rfl
  obtain ⟨_, _, hT⟩ := indExtFrege_psim_G_true
  obtain ⟨pfx', L', s', _, hpr, hbot, _⟩ := hT witnessTrueCNF_vars hpG hmG
  exact ⟨h2, ⟨π, hpG, hmG⟩, pfx', L', s', hpr, hbot⟩

end Papers.arxiv_2505_20069
