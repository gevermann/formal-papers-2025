module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saumya Shah, Patrick Rebentrost, "Efficient
   Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory",
   arXiv:2511.23160, https://arxiv.org/abs/2511.23160. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23160.Models

/-!
# Concrete Validation Tables, Formalization-Note Counterexamples, and Non-Vacuity Witnesses

Formalizes concrete generator verifications for Tables 1–4, Example Eq. `eq:exampleforgraph`
(Sec. IV.1), compiling counterexamples for the formalization notes in `README.md`, and
unconditional non-degenerate joint-hypothesis witnesses for Propositions 1–3 of Saumya Shah and
Patrick Rebentrost, *Efficient Identification of Permutation Symmetries in Many-Body Hamiltonians
via Graph Theory* (`arXiv:2511.23160`, `main.tex`).

## Main definitions

- `tfim2DHorizRefl`, `tfim2DVertRefl`, `tfim2DDiagRefl`: reflections `P_{1.5}`, `P_{2.5}`,
  and `(2 4)` on the `2 × 2` square lattice (`main.tex:294–302, 629`).
- `exampleGraphHamiltonian`: the 3-qubit, 6-term example Hamiltonian (`eq:exampleforgraph`,
  `main.tex:350–352`).

## Main results

- `table1_n5_cycle_forms`: explicit cycle-form check for Table 1 (`n = 5`, `main.tex:558`).
- `tfim2DSquare_table4_generators`: Table 4 generators `{(2 4), (1 2)(3 4)}` generate the full
  `D_4` symmetry group of `tfim2DSquare J Ω` (`main.tex:629`).
- `counterexample_tfim2d_generators_v4`, `counterexample_tfim2d_comp_ne_vertical`,
  `counterexample_obc_axis_index`, `counterexample_inhom_tfim_two`: compiling counterexamples
  documented in `README.md` `## Formalization Notes`.
- `exampleGraphHamiltonian_properties`: vertex count `9`, edge count `13`, and trivial symmetry
  group for Eq. `eq:exampleforgraph`.
- `nonvacuity_prop1_prop3_tfim5`, `nonvacuity_prop2_permEquiv`: unconditional non-degenerate
  joint witnesses for Propositions 1–3.
-/

public section

namespace Papers.arxiv_2511_23160

/-! ### Concrete generator checks and 1D/2D TFIM formalization notes -/

section ConcreteValidation

/-- Explicit cycle-form verification of Table 1 (`main.tex:558`) for `n = 5`:
`P_1 = (2 5)(3 4)` (0-based `(1 4)(2 3)`) and `P_4 = (1 2)(3 5)` (0-based `(0 1)(2 4)`). -/
theorem table1_n5_cycle_forms :
    table1GenP1 5 = Equiv.swap (1 : Fin 5) 4 * Equiv.swap 2 3 ∧
    table1GenP2 5 = Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 4 := by
  constructor
  · ext k
    rw [table1GenP1_apply]
    fin_cases k <;> decide
  · ext k
    rw [table1GenP2_apply]
    fin_cases k <;> decide

/-- Counterexample witnessing the 1-based vs 0-based reflection-axis indexing slip between
`main.tex:242` (`P_{(n-1)/2}`) and `main.tex:599` (`P_{(n+1)/2}`): for `n = 5`, 1-based `P_2`
(`k ↦ (4 - k) mod 5`, swapping `1 ↔ 3` and `4 ↔ 5`) is not a symmetry of `tfim1DOBC 5 J Ω`
(`J ≠ 0`), whereas `chainRevPerm 5` (`P_3 = (1 5)(2 4)`) is. -/
theorem counterexample_obc_axis_index {J : ℂ} (hJ : J ≠ 0) (Ω : ℂ) :
    let p2 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 3 4
    p2 ∉ symmetryGroup (tfim1DOBC 5 J Ω) ∧
    chainRevPerm 5 ∈ symmetryGroup (tfim1DOBC 5 J Ω) := by
  intro p2
  rw [tfim1DOBC_symmetryGroup_eq_pathAut hJ Ω,
    mem_graphAutSubgroup_iff, mem_graphAutSubgroup_iff]
  constructor
  · intro h
    have hadj : (SimpleGraph.pathGraph 5).Adj 2 3 := by
      simp [SimpleGraph.pathGraph_adj]
    have hbad := (h 2 3).2 hadj
    have hp2_2 : p2 2 = 0 := by decide
    have hp2_3 : p2 3 = 4 := by decide
    rw [hp2_2, hp2_3, SimpleGraph.pathGraph_adj] at hbad
    omega
  · intro u v
    rw [chainRevPerm_apply, chainRevPerm_apply, ← TauCeti.pathGraphRevIso_apply u,
      ← TauCeti.pathGraphRevIso_apply v]
    exact (TauCeti.pathGraphRevIso 5).map_adj_iff

/-- Sharpness witness for `tfim1DInhomOBC_symmetryGroup_eq_bot`: when `n = 2`, there is only one
edge, so even with distinct nonzero edge couplings and uniform transverse field `Ω`, swapping the
two sites is a non-trivial symmetry. -/
theorem counterexample_inhom_tfim_two (J : Fin 1 → ℂ) (Ω : ℂ) :
    Equiv.swap (0 : Fin 2) 1 ∈ symmetryGroup (tfim1DInhomOBC 2 J (fun _ ↦ Ω)) := by
  classical
  rw [mem_symmetryGroup_iff_apply]
  intro p
  rw [tfim1DInhomOBC_apply, tfim1DInhomOBC_apply]
  have hZ : (∃ e : Fin 1, permAction (Equiv.swap (0 : Fin 2) 1) p =
      twoSitePauli (⟨e.val, by omega⟩ : Fin 2) (⟨e.val + 1, by omega⟩ : Fin 2) .Z) ↔
      (∃ e : Fin 1, p =
        twoSitePauli (⟨e.val, by omega⟩ : Fin 2) (⟨e.val + 1, by omega⟩ : Fin 2) .Z) := by
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e, ?_⟩
      have he0 : e = 0 := Subsingleton.elim e 0
      subst he0
      have h' := congrArg (permAction (Equiv.swap (0 : Fin 2) 1)) he
      rw [← permAction_mul, Equiv.swap_mul_self, permAction_one, permAction_twoSitePauli] at h'
      simpa [twoSitePauli_comm] using h'
    · rintro ⟨e, rfl⟩
      refine ⟨e, ?_⟩
      have he0 : e = 0 := Subsingleton.elim e 0
      subst he0
      rw [permAction_twoSitePauli]
      simp [twoSitePauli_comm]
  have hX : (∃ i : Fin 2, permAction (Equiv.swap (0 : Fin 2) 1) p = singleSitePauli i .X) ↔
      (∃ i : Fin 2, p = singleSitePauli i .X) := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Equiv.swap 0 1 i, ?_⟩
      have h' := congrArg (permAction (Equiv.swap (0 : Fin 2) 1)) hi
      rw [← permAction_mul, Equiv.swap_mul_self, permAction_one, permAction_singleSitePauli] at h'
      exact h'
    · rintro ⟨i, rfl⟩
      exact ⟨Equiv.swap 0 1 i, permAction_singleSitePauli _ i .X⟩
  by_cases hZ1 : ∃ e : Fin 1, permAction (Equiv.swap (0 : Fin 2) 1) p =
      twoSitePauli (⟨e.val, by omega⟩ : Fin 2) (⟨e.val + 1, by omega⟩ : Fin 2) .Z
  · have hZ2 := hZ.1 hZ1
    simp only [hZ1, hZ2, ↓reduceDIte]
    congr 1
    exact congrArg J (Subsingleton.elim _ _)
  · have hZ2 : ¬ ∃ e : Fin 1, p =
        twoSitePauli (⟨e.val, by omega⟩ : Fin 2) (⟨e.val + 1, by omega⟩ : Fin 2) .Z :=
      fun h ↦ hZ1 (hZ.2 h)
    simp only [hZ1, hZ2, ↓reduceDIte]
    by_cases hX1 : ∃ i : Fin 2, permAction (Equiv.swap (0 : Fin 2) 1) p = singleSitePauli i .X
    · simp only [hX1, hX.1 hX1, ↓reduceDIte]
    · have hX2 : ¬ ∃ i : Fin 2, p = singleSitePauli i .X := fun h ↦ hX1 (hX.2 h)
      simp only [hX1, hX2, ↓reduceDIte]

/-- Horizontal reflection `P_{1.5} = (1 2)(3 4)` in 0-based indexing (`(0 1)(2 3)`,
`main.tex:294–297, 629`). -/
def tfim2DHorizRefl : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

/-- Vertical reflection `P_{2.5} = (1 4)(2 3)` in 0-based indexing (`(0 3)(1 2)`,
`main.tex:298–301`). -/
def tfim2DVertRefl : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 3 * Equiv.swap 1 2

/-- Diagonal reflection `(2 4)` in 0-based indexing (`(1 3)`, Table 4 `main.tex:629`). -/
def tfim2DDiagRefl : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 3

/-- **Table 4 validation** (`main.tex:629`): the two generators `{(2 4), (1 2)(3 4)}` found in
Table 4 genuinely generate the full `D_4` symmetry group of the `2 × 2` square-lattice TFIM. -/
theorem tfim2DSquare_table4_generators {J : ℂ} (hJ : J ≠ 0) (Ω : ℂ) :
    Subgroup.closure ({tfim2DDiagRefl, tfim2DHorizRefl} : Set (Equiv.Perm (Fin 4))) =
      symmetryGroup (tfim2DSquare J Ω) := by
  have h1 : tfim2DDiagRefl = table1GenP1 4 := by
    ext k
    rw [table1GenP1_apply]
    fin_cases k <;> decide
  have h2 : tfim2DHorizRefl = table1GenP2 4 := by
    ext k
    rw [table1GenP2_apply]
    fin_cases k <;> decide
  rw [h1, h2, tfim2DSquare_symmetryGroup_eq_tfim1DPBC]
  exact tfim1DPBC_table1_generators (n := 4) (by omega) hJ Ω

/-- **Case-1 counterexample to Sec. III.3.2 (`main.tex:291–302`)**: the horizontal and vertical
reflections `P_{1.5} = (1 2)(3 4)` and `P_{2.5} = (1 4)(2 3)` commute and generate only the
Klein four-group `V_4` of order `4 ≠ 8` (missing the diagonal reflection `(2 4)`), rather than
the full symmetry group `D_4` of `tfim2DSquare J Ω`. (Documented in `README.md`
`## Formalization Notes`.) -/
theorem counterexample_tfim2d_generators_v4 {J : ℂ} (hJ : J ≠ 0) (Ω : ℂ) :
    let H4 : Subgroup (Equiv.Perm (Fin 4)) :=
      Subgroup.closure {tfim2DHorizRefl, tfim2DVertRefl}
    tfim2DDiagRefl ∈ symmetryGroup (tfim2DSquare J Ω) ∧
    tfim2DDiagRefl ∉ H4 ∧
    H4 ≠ symmetryGroup (tfim2DSquare J Ω) ∧
    Nat.card H4 = 4 := by
  intro H4
  have hdiag_mem : tfim2DDiagRefl ∈ symmetryGroup (tfim2DSquare J Ω) := by
    rw [← tfim2DSquare_table4_generators hJ Ω]
    exact Subgroup.subset_closure (by simp)
  let V4set : Finset (Equiv.Perm (Fin 4)) :=
    {1, tfim2DHorizRefl, tfim2DVertRefl, tfim2DHorizRefl * tfim2DVertRefl}
  have hH4_eq : ∀ σ : Equiv.Perm (Fin 4), σ ∈ H4 ↔ σ ∈ V4set := by
    intro σ
    constructor
    · intro hσ
      refine Subgroup.closure_induction (p := fun x _ ↦ x ∈ V4set)
        (fun x hx ↦ ?_) (by simp [V4set]) (fun x y _ _ hx hy ↦ ?_) (fun x _ hx ↦ ?_) hσ
      · rcases hx with rfl | rfl <;> simp [V4set]
      · simp only [V4set, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first
          | (left; decide)
          | (right; left; decide)
          | (right; right; left; decide)
          | (right; right; right; decide)
      · simp only [V4set, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;>
          first
          | (left; decide)
          | (right; left; decide)
          | (right; right; left; decide)
          | (right; right; right; decide)
    · intro hσ
      simp only [V4set, Finset.mem_insert, Finset.mem_singleton] at hσ
      have ha : tfim2DHorizRefl ∈ H4 := Subgroup.subset_closure (by simp)
      have hb : tfim2DVertRefl ∈ H4 := Subgroup.subset_closure (by simp)
      rcases hσ with rfl | rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact ha
      · exact hb
      · exact Subgroup.mul_mem _ ha hb
  have hdiag_notMem : tfim2DDiagRefl ∉ H4 := by
    rw [hH4_eq]
    decide
  have hne : H4 ≠ symmetryGroup (tfim2DSquare J Ω) := by
    intro heq
    rw [heq] at hdiag_notMem
    exact hdiag_notMem hdiag_mem
  have hcard : Nat.card H4 = 4 := by
    classical
    rw [Nat.card_eq_fintype_card]
    have hcard_eq : Fintype.card H4 = V4set.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, (hH4_eq x.1).1 x.2⟩
          invFun := fun x ↦ ⟨x.1, (hH4_eq x.1).2 x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq]
    decide
  exact ⟨hdiag_mem, hdiag_notMem, hne, hcard⟩

/-- **Case-1 counterexample to Sec. V.1 (`main.tex:634`)**: the composition
`P_{1.5} ∘ (2 4)` is the 4-cycle `(1 2 3 4)` (order 4), not the vertical reflection
`P_{2.5} = (1 4)(2 3)` (order 2); rather `P_{2.5}` is the conjugate
`(2 4) ∘ P_{1.5} ∘ (2 4)`. (Documented in `README.md` `## Formalization Notes`.) -/
theorem counterexample_tfim2d_comp_ne_vertical :
    tfim2DHorizRefl * tfim2DDiagRefl ≠ tfim2DVertRefl ∧
    tfim2DHorizRefl * tfim2DDiagRefl = cycleRotPerm 4 1 ∧
    (tfim2DHorizRefl * tfim2DDiagRefl) ^ 2 ≠ 1 ∧
    tfim2DDiagRefl * tfim2DHorizRefl * tfim2DDiagRefl = tfim2DVertRefl ∧
    tfim2DVertRefl ^ 2 = 1 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  ext k
  rw [cycleRotPerm_apply]
  fin_cases k <;> decide

end ConcreteValidation

/-! ### Example Eq. `eq:exampleforgraph` and Non-Degenerate Joint Witnesses -/

section Witnesses

/-- Helper builder for a 3-qubit Pauli string. -/
private def p3 (a b c : PauliOp) : PauliString (Fin 3) :=
  fun i ↦ match i with | 0 => a | 1 => b | 2 => c

/-- The 3-qubit, 6-term example Hamiltonian from Sec. IV.1, Eq. `eq:exampleforgraph`
(`main.tex:350–352`):
`H = -1 · IXY + 1 · YZZ - 2 · YXI + 2 · ZIZ - 3 · XXI + 3 · YZI`. -/
noncomputable def exampleGraphHamiltonian : PauliHamiltonian (Fin 3) :=
  Finsupp.single (p3 .I .X .Y) (-1) +
  Finsupp.single (p3 .Y .Z .Z) 1 +
  Finsupp.single (p3 .Y .X .I) (-2) +
  Finsupp.single (p3 .Z .I .Z) 2 +
  Finsupp.single (p3 .X .X .I) (-3) +
  Finsupp.single (p3 .Y .Z .I) 3

private theorem exampleGraphHamiltonian_support :
    exampleGraphHamiltonian.support =
      {p3 .I .X .Y, p3 .Y .Z .Z, p3 .Y .X .I, p3 .Z .I .Z, p3 .X .X .I, p3 .Y .Z .I} := by
  ext p
  simp only [Finsupp.mem_support_iff, exampleGraphHamiltonian, Finsupp.add_apply,
    Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  have hne : ∀ a b c a' b' c' : PauliOp,
      p3 a b c = p3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c'
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  have hp : p = p3 (p 0) (p 1) (p 2) := by
    funext i; fin_cases i <;> rfl
  rw [hp]
  cases p 0 <;> cases p 1 <;> cases p 2 <;> simp only [hne] <;> norm_num

private theorem pauliWeight_p3 (a b c : PauliOp) :
    pauliWeight (p3 a b c) =
      (if a = .I then 0 else 1) + (if b = .I then 0 else 1) + (if c = .I then 0 else 1) := by
  rw [pauliWeight_eq_card]
  have hsupp : pauliSupport (p3 a b c) =
      (Finset.univ : Finset (Fin 3)).filter (fun i ↦ p3 a b c i ≠ .I) := by
    ext i
    simp [mem_pauliSupport]
  rw [hsupp]
  have hfin : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hfin]
  cases a <;> cases b <;> cases c <;> decide

private theorem exampleGraphHamiltonian_apply_distinct {q : PauliString (Fin 3)}
    (hq : q ∈ ({p3 .Y .Z .Z, p3 .Y .X .I, p3 .Z .I .Z, p3 .X .X .I, p3 .Y .Z .I} :
      Finset (PauliString (Fin 3)))) :
    exampleGraphHamiltonian q ≠ -1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [exampleGraphHamiltonian, Finsupp.add_apply, Finsupp.single_apply]
     have hne : ∀ a b c a' b' c' : PauliOp,
         p3 a b c = p3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
       intro a b c a' b' c'
       exact ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
         by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
     simp only [hne]
     norm_num)

/-- Structural and symmetry properties of Example Eq. `eq:exampleforgraph` (`main.tex:350–352`):
the constructed bipartite graph has `6` term vertices (`9` total vertices), `13` edges, and
trivial symmetry and automorphism groups. -/
theorem exampleGraphHamiltonian_properties :
    exampleGraphHamiltonian.support.card = 6 ∧
    Fintype.card (HamVertex exampleGraphHamiltonian) = 9 ∧
    (hamiltonianSimpleGraph exampleGraphHamiltonian).edgeFinset.card = 13 ∧
    symmetryGroup exampleGraphHamiltonian = ⊥ := by
  have hcard_supp : exampleGraphHamiltonian.support.card = 6 := by
    rw [exampleGraphHamiltonian_support]
    decide
  have hcard_v : Fintype.card (HamVertex exampleGraphHamiltonian) = 9 := by
    rw [hamiltonianGraph_card_vertices, hcard_supp]
    decide
  have hcard_e : (hamiltonianSimpleGraph exampleGraphHamiltonian).edgeFinset.card = 13 := by
    rw [hamiltonianGraph_card_edges, exampleGraphHamiltonian_support]
    have hdisj : ({p3 .I .X .Y, p3 .Y .Z .Z, p3 .Y .X .I, p3 .Z .I .Z,
        p3 .X .X .I, p3 .Y .Z .I} : Finset (PauliString (Fin 3))).sum pauliWeight =
        pauliWeight (p3 .I .X .Y) + pauliWeight (p3 .Y .Z .Z) + pauliWeight (p3 .Y .X .I) +
        pauliWeight (p3 .Z .I .Z) + pauliWeight (p3 .X .X .I) + pauliWeight (p3 .Y .Z .I) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hdisj]
    simp only [pauliWeight_p3]
    decide
  have hsym : symmetryGroup exampleGraphHamiltonian = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    have hval := (mem_symmetryGroup_iff_apply _ σ).1 hσ (p3 .I .X .Y)
    have hIXY : exampleGraphHamiltonian (p3 .I .X .Y) = -1 := by
      simp only [exampleGraphHamiltonian, Finsupp.add_apply, Finsupp.single_apply]
      have h1 : p3 .Y .Z .Z ≠ p3 .I .X .Y := by decide
      have h2 : p3 .Y .X .I ≠ p3 .I .X .Y := by decide
      have h3 : p3 .Z .I .Z ≠ p3 .I .X .Y := by decide
      have h4 : p3 .X .X .I ≠ p3 .I .X .Y := by decide
      have h5 : p3 .Y .Z .I ≠ p3 .I .X .Y := by decide
      simp [h1, h2, h3, h4, h5]
    rw [hIXY] at hval
    have hmem : permAction σ (p3 .I .X .Y) ∈ exampleGraphHamiltonian.support := by
      rw [Finsupp.mem_support_iff, hval]
      norm_num
    rw [exampleGraphHamiltonian_support] at hmem
    have heq_p : permAction σ (p3 .I .X .Y) = p3 .I .X .Y := by
      rcases Finset.mem_insert.1 hmem with h | hrest
      · exact h
      · exact (exampleGraphHamiltonian_apply_distinct hrest hval).elim
    have h0 : σ 0 = 0 := by
      have h := congrFun heq_p (σ 0)
      rw [permAction_apply_self] at h
      have hcases : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by
        generalize σ 0 = x; fin_cases x <;> simp
      rcases hcases with hx | hx | hx
      · exact hx
      · rw [hx] at h; exact nomatch h
      · rw [hx] at h; exact nomatch h
    have h1 : σ 1 = 1 := by
      have h := congrFun heq_p (σ 1)
      rw [permAction_apply_self] at h
      have hcases : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by
        generalize σ 1 = x; fin_cases x <;> simp
      rcases hcases with hx | hx | hx
      · rw [hx] at h; exact nomatch h
      · exact hx
      · rw [hx] at h; exact nomatch h
    have h2 : σ 2 = 2 := by
      have h := congrFun heq_p (σ 2)
      rw [permAction_apply_self] at h
      have hcases : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by
        generalize σ 2 = x; fin_cases x <;> simp
      rcases hcases with hx | hx | hx
      · rw [hx] at h; exact nomatch h
      · rw [hx] at h; exact nomatch h
      · exact hx
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
    · exact congrArg Fin.val h2
  exact ⟨hcard_supp, hcard_v, hcard_e, hsym⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Propositions 1 and 3 on a 5-qubit
1D homogeneous PBC TFIM (`k = 2`, `d = 2`, non-abelian symmetry group `D_5` of order 10). -/
theorem nonvacuity_prop1_prop3_tfim5 :
    let H := tfim1DPBC 5 1 1
    IsKLocal H 2 ∧
    HasBoundedInteractionDegree H 2 ∧
    (hamiltonianSimpleGraph H).maxDegree ≤ qubitDegreeBound 2 2 ∧
    Nat.card (ColoredGraph.Aut (hamiltonianGraph H)) = 10 ∧
    Nonempty (ColoredGraph.Aut (hamiltonianGraph H) ≃* DihedralGroup 5) := by
  intro H
  have hJ : (1 : ℂ) ≠ 0 := one_ne_zero
  have hk : IsKLocal H 2 := tfim1DPBC_isKLocal 5 1 1
  have hd : HasBoundedInteractionDegree H 2 := tfim1DPBC_hasBoundedInteractionDegree hJ 1
  refine ⟨hk, hd, hamiltonianGraph_maxDegree_le hk hd, ?_,
    ⟨tfim1DPBC_graphAut_iso_dihedral (by omega) hJ 1⟩⟩
  rw [Nat.card_congr (tfim1DPBC_graphAut_iso_dihedral (by omega) hJ 1).toEquiv,
    DihedralGroup.nat_card]

/-- Unconditional non-degenerate witness for Proposition 2 on 4 qubits: exhibits distinct
permutation-equivalent Hamiltonians `H₁ ≠ H₂` with isomorphic coloured bipartite graphs, and a
non-equivalent Hamiltonian `H₃` whose coloured bipartite graph is not isomorphic to `G(H₁)`. -/
theorem nonvacuity_prop2_permEquiv :
    ∃ H₁ H₂ H₃ : PauliHamiltonian (Fin 4),
      H₁ ≠ H₂ ∧
      PermEquiv H₁ H₂ ∧
      Nonempty (ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) ∧
      ¬ PermEquiv H₁ H₃ ∧
      IsEmpty (ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₃)) := by
  let H₁ : PauliHamiltonian (Fin 4) :=
    Finsupp.single (twoSitePauli 0 1 .Z) 1 + Finsupp.single (singleSitePauli 0 .X) 2
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let H₂ : PauliHamiltonian (Fin 4) := permActionHam σ H₁
  let H₃ : PauliHamiltonian (Fin 4) :=
    Finsupp.single (twoSitePauli 0 1 .Z) 1 + Finsupp.single (singleSitePauli 2 .X) 2
  have h12 : PermEquiv H₁ H₂ := (permEquiv_iff H₁ H₂).2 ⟨σ, rfl⟩
  have hne : H₁ ≠ H₂ := by
    intro heq
    have h0 := congrArg (fun K : PauliHamiltonian (Fin 4) ↦ K (singleSitePauli 0 .X)) heq
    have hH1 : H₁ (singleSitePauli 0 .X) = 2 := by
      simp only [H₁, Finsupp.add_apply, Finsupp.single_apply]
      have hne_z : twoSitePauli (0 : Fin 4) 1 .Z ≠ singleSitePauli 0 .X :=
        twoSitePauli_Z_ne_singleSitePauli_X 0 1 0
      simp [hne_z]
    have hH2 : H₂ (singleSitePauli 0 .X) = 0 := by
      have hσ0 : σ⁻¹ 0 = 2 := by decide
      simp only [H₂, permActionHam_apply, permAction_singleSitePauli, hσ0,
        H₁, Finsupp.add_apply, Finsupp.single_apply]
      have hne_z : twoSitePauli (0 : Fin 4) 1 .Z ≠ singleSitePauli 2 .X :=
        twoSitePauli_Z_ne_singleSitePauli_X 0 1 2
      have hne_x : singleSitePauli (0 : Fin 4) .X ≠ singleSitePauli 2 .X := by
        intro h
        have h0' := congrFun h 0
        simp [singleSitePauli_apply] at h0'
      simp [hne_z, hne_x]
    rw [hH1, hH2] at h0
    norm_num at h0
  have h13 : ¬ PermEquiv H₁ H₃ := by
    intro hpe
    rcases (permEquiv_iff H₁ H₃).1 hpe with ⟨τ, hτ⟩
    have hZ : H₃ (twoSitePauli (τ 0) (τ 1) .Z) = 1 := by
      have h := congrArg (fun K : PauliHamiltonian (Fin 4) ↦
        K (permAction τ (twoSitePauli 0 1 .Z))) hτ
      rw [permActionHam_apply_permAction, permAction_twoSitePauli] at h
      rw [← h]
      simp only [H₁, Finsupp.add_apply, Finsupp.single_apply]
      have hne_x : singleSitePauli (0 : Fin 4) .X ≠ twoSitePauli 0 1 .Z :=
        (twoSitePauli_Z_ne_singleSitePauli_X 0 1 0).symm
      simp [hne_x]
    have hX : H₃ (singleSitePauli (τ 0) .X) = 2 := by
      have h := congrArg (fun K : PauliHamiltonian (Fin 4) ↦
        K (permAction τ (singleSitePauli 0 .X))) hτ
      rw [permActionHam_apply_permAction, permAction_singleSitePauli] at h
      rw [← h]
      simp only [H₁, Finsupp.add_apply, Finsupp.single_apply]
      have hne_z : twoSitePauli (0 : Fin 4) 1 .Z ≠ singleSitePauli 0 .X :=
        twoSitePauli_Z_ne_singleSitePauli_X 0 1 0
      simp [hne_z]
    have hτ0_in : τ 0 = 0 ∨ τ 0 = 1 := by
      simp only [H₃, Finsupp.add_apply, Finsupp.single_apply] at hZ
      have hne_x : singleSitePauli (2 : Fin 4) .X ≠ twoSitePauli (τ 0) (τ 1) .Z :=
        (twoSitePauli_Z_ne_singleSitePauli_X (τ 0) (τ 1) 2).symm
      rw [ite_eq_right (fun h ↦ (hne_x h).elim), add_zero] at hZ
      by_cases hmatch : twoSitePauli (0 : Fin 4) 1 .Z = twoSitePauli (τ 0) (τ 1) .Z
      · have hp := (twoSitePauli_eq_iff (by decide) (τ.injective.ne (by decide))
          (by decide)).1 hmatch
        rcases hp with ⟨h0, _⟩ | ⟨_, h1⟩
        · left; exact h0.symm
        · right; exact h1.symm
      · rw [ite_eq_right (fun h ↦ (hmatch h).elim)] at hZ
        norm_num at hZ
    have hτ0_eq2 : τ 0 = 2 := by
      simp only [H₃, Finsupp.add_apply, Finsupp.single_apply] at hX
      have hne_z : twoSitePauli (0 : Fin 4) 1 .Z ≠ singleSitePauli (τ 0) .X :=
        twoSitePauli_Z_ne_singleSitePauli_X 0 1 (τ 0)
      rw [ite_eq_right (fun h ↦ (hne_z h).elim), zero_add] at hX
      by_cases hmatch : singleSitePauli (2 : Fin 4) .X = singleSitePauli (τ 0) .X
      · have h2 := congrFun hmatch 2
        simp only [singleSitePauli_apply, ↓reduceIte] at h2
        by_contra hne2
        have hne2' : (2 : Fin 4) ≠ τ 0 := fun h ↦ hne2 h.symm
        simp only [hne2', ↓reduceIte] at h2
        exact nomatch h2
      · rw [ite_eq_right (fun h ↦ (hmatch h).elim)] at hX
        norm_num at hX
    rcases hτ0_in with h | h <;> rw [hτ0_eq2] at h <;> exact nomatch h
  refine ⟨H₁, H₂, H₃, hne, h12, (permEquiv_iff_nonempty_graphIso H₁ H₂).1 h12, h13, ?_⟩
  exact ⟨fun φ ↦ h13 ((permEquiv_iff_nonempty_graphIso H₁ H₃).2 ⟨φ⟩)⟩

end Witnesses

end Papers.arxiv_2511_23160

end
