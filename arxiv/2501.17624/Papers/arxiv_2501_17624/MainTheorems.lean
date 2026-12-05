module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Koch, Paul J. Truman, "Constructing
   skew bracoids via abelian maps, and solutions to the {Y}ang-{B}axter equation",
   arXiv:2501.17624, https://arxiv.org/abs/2501.17624. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17624.Section5

/-!
# Main Theorems A, B, and C (`arXiv:2501.17624`, Section 1)

This module assembles the headline results Theorems A, B, and C of Alan Koch and Paul J. Truman,
*Constructing skew bracoids via abelian maps, and solutions to the Yang--Baxter equation*
(`arXiv:2501.17624`), together with joint intended-domain non-vacuity checks on genuine
non-abelian groups and a counterexample clarifying the brace list in Theorems A(3) and B(3):

- **Theorem A (`theorem_A`)**: for a group $G$, $\psi \in \mathrm{Ab}(G)$, and $H \le (G, \cdot)$
  with conditions $C_1 : [G, \phi(H)] \le H$ and $C_2 : H \trianglelefteq (G, \cdot)$:
  1. $H$ is a strong left ideal of $(G, \circ, \cdot)$ and $(G, \circ', \cdot)$ iff $C_1$;
  2. $H$ is a strong left ideal of $(G, \cdot, \circ)$ and $(G, \cdot', \circ)$ iff $C_2$;
  3. $H$ is a two-sided ideal of all four skew left braces $(G, \cdot, \circ)$,
     $(G, \cdot', \circ)$, $(G, \circ, \cdot)$, and $(G, \circ', \cdot)$ iff $C_1 \wedge C_2$.
- **Theorem B (`theorem_B_part1`, `theorem_B_part2`, `theorem_B_part3`)**:
  1. under $C_1$, $(G, \cdot, G/H, \circ, \odot)$ and $(G, \cdot, G/H, \circ', \odot)$ are skew
     bracoids;
  2. under $C_2$, $(G, \circ, G/H, \cdot, \odot)$ and $(G, \circ, G/H, \cdot', \odot)$ are skew
     bracoids;
  3. under $C_1 \wedge C_2$, the quotients $(G/H, \cdot, \circ)$, $(G/H, \cdot', \circ)$,
     $(G/H, \circ, \cdot)$, and $(G/H, \circ', \cdot)$ are skew left braces.
- **Theorem C (`theorem_C`)**:
  1. for idempotent $\psi \in \mathrm{Ab}(G)$, `ybe1Map ψ` is a right non-degenerate set-theoretic
     Yang--Baxter solution on $G$, and is left non-degenerate iff $\psi$ is fixed-point free;
  2. for $G = G_1 \times G_2$, $\alpha \in \mathrm{Ab}(G_1, G_2)$, and
     $\beta \in \mathrm{Ab}(G_2, G_1)$, `ybe2Map α β` is a right non-degenerate set-theoretic
     Yang--Baxter solution on $G_1 \times G_2$, and is left non-degenerate iff $G_1$ is trivial.
- **Opposite-multiplication counterexample (`dot_circleOpp_not_brace_s4`)**: on $S_4$ with the
  abelian map sending odd permutations to $(0\,1)$, the triple $(S_4, \cdot, \circ')$ fails the
  left skew-brace law $g \circ' (h k) = (g \circ' h) g^{-1} (g \circ' k)$, confirming that the
  occurrence of $(G, \cdot, \circ')$ in Theorems A(3) and B(3) is a typographical swap for
  $(G, \cdot', \circ)$ / $(G, \circ, \cdot)$ (see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2501_17624.theorem_A`: Theorem A.
- `Papers.arxiv_2501_17624.theorem_B_part1`, `Papers.arxiv_2501_17624.theorem_B_part2`,
  `Papers.arxiv_2501_17624.theorem_B_part3`: Theorem B.
- `Papers.arxiv_2501_17624.theorem_C`: Theorem C together with left non-degeneracy
  characterizations.
- `Papers.arxiv_2501_17624.dot_circleOpp_not_brace_s4`: counterexample showing $(G, \cdot, \circ')$
  is not in general a skew left brace (see `README.md#formalization-notes` for Theorems A(3) and
  B(3)).
- `Papers.arxiv_2501_17624.nonvacuity_d4_theorems_AB`,
  `Papers.arxiv_2501_17624.nonvacuity_theorem_C`: joint intended-domain witnesses on non-abelian
  groups.

## Source correspondence

- `Bracoids_and_Abelian_Maps.tex` Section 1 (Theorems A, B, and C).
-/

@[expose] public section

namespace Papers.arxiv_2501_17624

open Group Group.AbelianMap Group.AbelianMap.BiSkew

section MainTheorems

variable {G : Type*} [Group G] (ψ : AbelianMap G G)

/-- Complete characterization of strong left ideals and two-sided ideals in each of the four skew
left braces $(G, \cdot, \circ)$, $(G, \cdot', \circ)$, $(G, \circ, \cdot)$, and
$(G, \circ', \cdot)$ arising from an abelian endomorphism $\psi \in \mathrm{Ab}(G)$. -/
theorem theorem_A (H : Subgroup G) :
    (((∃ S : SkewLeftBrace.Subbrace (BiSkewBrace.Swap (BiSkew ψ)),
          (∀ x, x ∈ S ↔ x.val.val ∈ H) ∧ S.IsStrongLeftIdeal) ↔
        commutatorPhiLe ψ H) ∧
      ((∃ T : SkewLeftBrace.Subbrace (SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ))),
          (∀ y, y ∈ T ↔ y.unop.val.val ∈ H) ∧ T.IsStrongLeftIdeal) ↔
        commutatorPhiLe ψ H)) ∧
    (((∃ S : SkewLeftBrace.Subbrace (BiSkew ψ),
          (∀ x, x ∈ S ↔ x.val ∈ H) ∧ S.IsStrongLeftIdeal) ↔
        H.Normal) ∧
      ((∃ T : SkewLeftBrace.Subbrace (SkewLeftBrace.Opposite (BiSkew ψ)),
          (∀ y, y ∈ T ↔ y.unop.val ∈ H) ∧ T.IsStrongLeftIdeal) ↔
        H.Normal)) ∧
    (((∃ S : SkewLeftBrace.Subbrace (BiSkew ψ),
          (∀ x, x ∈ S ↔ x.val ∈ H) ∧ S.IsIdeal) ↔
        (commutatorPhiLe ψ H ∧ H.Normal)) ∧
      ((∃ T : SkewLeftBrace.Subbrace (SkewLeftBrace.Opposite (BiSkew ψ)),
          (∀ y, y ∈ T ↔ y.unop.val ∈ H) ∧ T.IsIdeal) ↔
        (commutatorPhiLe ψ H ∧ H.Normal)) ∧
      ((∃ U : SkewLeftBrace.Subbrace (BiSkewBrace.Swap (BiSkew ψ)),
          (∀ x, x ∈ U ↔ x.val.val ∈ H) ∧ U.IsIdeal) ↔
        (commutatorPhiLe ψ H ∧ H.Normal)) ∧
      ((∃ V : SkewLeftBrace.Subbrace (SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ))),
          (∀ y, y ∈ V ↔ y.unop.val.val ∈ H) ∧ V.IsIdeal) ↔
        (commutatorPhiLe ψ H ∧ H.Normal))) := by
  have h1a := isStrongLeftIdeal_swap_iff_commutatorPhiLe ψ H
  have h1b := (isStrongLeftIdeal_swap_iff_opp ψ H).symm.trans h1a
  have h2a := isStrongLeftIdeal_dot_iff_normal ψ H
  have h2b := isStrongLeftIdeal_opp_dot_iff_normal ψ H
  have hIdot :
      (∃ S : SkewLeftBrace.Subbrace (BiSkew ψ), (∀ x, x ∈ S ↔ x.val ∈ H) ∧ S.IsIdeal) ↔
        commutatorPhiLe ψ H ∧ H.Normal := by
    constructor
    · rintro ⟨S, hS, hI⟩
      have hN : H.Normal := h2a.mp ⟨S, hS, hI.1⟩
      have hSeq : S = subbraceDotOfNormal ψ H hN := by
        ext x; rw [hS, mem_subbraceDotOfNormal]
      rw [hSeq] at hI
      exact ⟨(isIdeal_dot_iff_commutatorPhiLe ψ H hN).mp hI, hN⟩
    · rintro ⟨hC, hN⟩
      exact ⟨subbraceDotOfNormal ψ H hN, fun _ ↦ Iff.rfl,
        (isIdeal_dot_iff_commutatorPhiLe ψ H hN).mpr hC⟩
  have hIoppDot :
      (∃ T : SkewLeftBrace.Subbrace (SkewLeftBrace.Opposite (BiSkew ψ)),
          (∀ y, y ∈ T ↔ y.unop.val ∈ H) ∧ T.IsIdeal) ↔
        commutatorPhiLe ψ H ∧ H.Normal := by
    rw [← hIdot]
    constructor
    · rintro ⟨T, hT, hI⟩
      refine ⟨SkewLeftBrace.Opposite.subbraceEquiv.symm T, fun x ↦ ?_, ?_⟩
      · have heq := SkewLeftBrace.Opposite.subbraceEquiv.apply_symm_apply T
        have hmem := SkewLeftBrace.Opposite.mem_subbraceEquiv
          (SkewLeftBrace.Opposite.subbraceEquiv.symm T) (SkewLeftBrace.Opposite.op x)
        rw [heq] at hmem
        rw [← hmem, hT]
      · rw [← SkewLeftBrace.Opposite.isIdeal_subbraceEquiv_iff,
          SkewLeftBrace.Opposite.subbraceEquiv.apply_symm_apply]
        exact hI
    · rintro ⟨S, hS, hI⟩
      refine ⟨SkewLeftBrace.Opposite.subbraceEquiv S, fun y ↦ ?_,
        (SkewLeftBrace.Opposite.isIdeal_subbraceEquiv_iff S).mpr hI⟩
      rw [SkewLeftBrace.Opposite.mem_subbraceEquiv, hS]
  have hIswap :
      (∃ U : SkewLeftBrace.Subbrace (BiSkewBrace.Swap (BiSkew ψ)),
          (∀ x, x ∈ U ↔ x.val.val ∈ H) ∧ U.IsIdeal) ↔
        commutatorPhiLe ψ H ∧ H.Normal := by
    constructor
    · rintro ⟨U, hU, hI⟩
      have hC : commutatorPhiLe ψ H := h1a.mp ⟨U, hU, hI.1⟩
      have hN : H.Normal := ⟨fun h hh g ↦ by
        have hc := hI.2.conj_mem (BiSkewBrace.Swap.of (BiSkew.of h)) ((hU _).mpr hh)
          (BiSkewBrace.Swap.of (BiSkew.of g))
        rw [SkewLeftBrace.Subbrace.mem_toSubgroup, hU] at hc
        exact hc⟩
      exact ⟨hC, hN⟩
    · rintro ⟨hC, hN⟩
      exact ⟨subbraceSwapOfCommutatorPhiLe ψ H hC, fun _ ↦ Iff.rfl,
        isIdeal_swap_of_commutatorPhiLe_of_normal ψ H hC hN⟩
  have hIoppSwap :
      (∃ V : SkewLeftBrace.Subbrace (SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ))),
          (∀ y, y ∈ V ↔ y.unop.val.val ∈ H) ∧ V.IsIdeal) ↔
        commutatorPhiLe ψ H ∧ H.Normal := by
    rw [← hIswap]
    constructor
    · rintro ⟨V, hV, hI⟩
      refine ⟨SkewLeftBrace.Opposite.subbraceEquiv.symm V, fun x ↦ ?_, ?_⟩
      · have heq := SkewLeftBrace.Opposite.subbraceEquiv.apply_symm_apply V
        have hmem := SkewLeftBrace.Opposite.mem_subbraceEquiv
          (SkewLeftBrace.Opposite.subbraceEquiv.symm V) (SkewLeftBrace.Opposite.op x)
        rw [heq] at hmem
        rw [← hmem, hV]
      · rw [← SkewLeftBrace.Opposite.isIdeal_subbraceEquiv_iff,
          SkewLeftBrace.Opposite.subbraceEquiv.apply_symm_apply]
        exact hI
    · rintro ⟨U, hU, hI⟩
      refine ⟨SkewLeftBrace.Opposite.subbraceEquiv U, fun y ↦ ?_,
        (SkewLeftBrace.Opposite.isIdeal_subbraceEquiv_iff U).mpr hI⟩
      rw [SkewLeftBrace.Opposite.mem_subbraceEquiv, hU]
  exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨hIdot, hIoppDot, hIswap, hIoppSwap⟩⟩

/-- Under $[G, \phi(H)] \le H$, both $(G, \cdot, G/H, \circ, \odot)$ and
$(G, \cdot, G/H, \circ', \odot)$ are skew bracoids. -/
theorem theorem_B_part1 (H : Subgroup G) (hC : commutatorPhiLe ψ H) :
    Nonempty (SkewBracoid (BiSkewBrace.Swap (BiSkew ψ))
        (SkewBracoid.StrongLeftIdealQuotient (subbraceSwapOfCommutatorPhiLe ψ H hC)
          (isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe ψ H hC))) ∧
      Nonempty (SkewBracoid (SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ)))
        (SkewBracoid.StrongLeftIdealQuotient
          (SkewLeftBrace.Opposite.subbraceEquiv (subbraceSwapOfCommutatorPhiLe ψ H hC))
          (isStrongLeftIdeal_opp_subbraceSwapOfCommutatorPhiLe ψ H hC))) :=
  ⟨⟨bigCircBracoid ψ H hC⟩, ⟨bigCircOppBracoid ψ H hC⟩⟩

/-- Under $H \trianglelefteq (G, \cdot)$, both $(G, \circ, G/H, \cdot, \odot)$ and
$(G, \circ, G/H, \cdot', \odot)$ are skew bracoids. -/
theorem theorem_B_part2 (H : Subgroup G) (hN : H.Normal) :
    Nonempty (SkewBracoid (BiSkew ψ)
        (SkewBracoid.StrongLeftIdealQuotient (subbraceDotOfNormal ψ H hN)
          (isStrongLeftIdeal_dot_of_normal ψ H hN))) ∧
      Nonempty (SkewBracoid (SkewLeftBrace.Opposite (BiSkew ψ))
        (SkewBracoid.StrongLeftIdealQuotient
          (SkewLeftBrace.Opposite.subbraceEquiv (subbraceDotOfNormal ψ H hN))
          (isStrongLeftIdeal_opp_dot_of_normal ψ H hN))) :=
  ⟨⟨bigDotBracoid ψ H hN⟩, ⟨bigDotOppBracoid ψ H hN⟩⟩

/-- Under both $[G, \phi(H)] \le H$ and $H \trianglelefteq (G, \cdot)$, the four quotients
$(G/H, \cdot, \circ)$, $(G/H, \cdot', \circ)$, $(G/H, \circ, \cdot)$, and $(G/H, \circ', \cdot)$
are skew left braces. -/
theorem theorem_B_part3 (H : Subgroup G) (hC : commutatorPhiLe ψ H) (hN : H.Normal) :
    Nonempty (SkewLeftBrace ((BiSkew ψ) ⧸
        (SkewLeftBrace.Ideal.ofSubbrace (subbraceDotOfNormal ψ H hN)
          ((isIdeal_dot_iff_commutatorPhiLe ψ H hN).mpr hC)).toAddSubgroup)) ∧
      Nonempty (SkewLeftBrace ((SkewLeftBrace.Opposite (BiSkew ψ)) ⧸
        (SkewLeftBrace.Ideal.ofSubbrace
          (SkewLeftBrace.Opposite.subbraceEquiv (subbraceDotOfNormal ψ H hN))
          ((isIdeal_opp_dot_iff_commutatorPhiLe ψ H hN).mpr hC)).toAddSubgroup)) ∧
      Nonempty (SkewLeftBrace ((BiSkewBrace.Swap (BiSkew ψ)) ⧸
        (SkewLeftBrace.Ideal.ofSubbrace (subbraceSwapOfCommutatorPhiLe ψ H hC)
          (isIdeal_swap_of_commutatorPhiLe_of_normal ψ H hC hN)).toAddSubgroup)) ∧
      Nonempty (SkewLeftBrace ((SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ))) ⧸
        (SkewLeftBrace.Ideal.ofSubbrace
          (SkewLeftBrace.Opposite.subbraceEquiv (subbraceSwapOfCommutatorPhiLe ψ H hC))
          ((SkewLeftBrace.Opposite.isIdeal_subbraceEquiv_iff _).mpr
            (isIdeal_swap_of_commutatorPhiLe_of_normal ψ H hC hN))).toAddSubgroup)) :=
  ⟨⟨quotientDotBrace ψ H hC hN⟩, ⟨quotientOppDotBrace ψ H hC hN⟩,
   ⟨quotientSwapBrace ψ H hC hN⟩, ⟨quotientOppSwapBrace ψ H hC hN⟩⟩

/-- Right non-degenerate Yang--Baxter solution on $G$ from an idempotent abelian endomorphism
$\psi \in \mathrm{Ab}(G)$, together with its left non-degeneracy characterization. -/
theorem theorem_C_part1 (hidem : ∀ g : G, ψ (ψ g) = ψ g) :
    YangBaxter.IsRightNondegenerateYBESolution (ybe1Map ψ) ∧
      (YangBaxter.IsLeftNondegenerateYBESolution (ybe1Map ψ) ↔ ψ.IsFixedPointFree) :=
  ⟨isRightNondegenerateYBESolution_ybe1Map ψ hidem,
    isLeftNondegenerateYBESolution_ybe1Map_iff ψ hidem⟩

end MainTheorems

section TheoremCCombined

/-- Right non-degenerate Yang--Baxter solution on $G_1 \times G_2$ from abelian maps
$\alpha \in \mathrm{Ab}(G_1, G_2)$ and $\beta \in \mathrm{Ab}(G_2, G_1)$, together with its left
non-degeneracy characterization. -/
theorem theorem_C_part2 {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    YangBaxter.IsRightNondegenerateYBESolution (ybe2Map α β) ∧
      (YangBaxter.IsLeftNondegenerateYBESolution (ybe2Map α β) ↔ Subsingleton G₁) :=
  ⟨isRightNondegenerateYBESolution_ybe2Map α β,
    isLeftNondegenerateYBESolution_ybe2Map_iff α β⟩

/-- Combined statement of both Yang--Baxter constructions (from idempotent abelian endomorphisms
and from pairs of abelian maps on direct products) and their exact left non-degeneracy criteria. -/
theorem theorem_C :
    (∀ {G : Type*} [Group G] (ψ : AbelianMap G G), (∀ g : G, ψ (ψ g) = ψ g) →
      YangBaxter.IsRightNondegenerateYBESolution (ybe1Map ψ) ∧
      (YangBaxter.IsLeftNondegenerateYBESolution (ybe1Map ψ) ↔ ψ.IsFixedPointFree)) ∧
    (∀ {G₁ G₂ : Type*} [Group G₁] [Group G₂]
        (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁),
      YangBaxter.IsRightNondegenerateYBESolution (ybe2Map α β) ∧
      (YangBaxter.IsLeftNondegenerateYBESolution (ybe2Map α β) ↔ Subsingleton G₁)) :=
  ⟨fun ψ hidem ↦ theorem_C_part1 ψ hidem, fun α β ↦ theorem_C_part2 α β⟩

end TheoremCCombined

section CounterexamplesAndWitnesses

/-- Counterexample on the non-abelian group $G = S_4$ with $\psi(\sigma) = 1$ ($\sigma \in A_4$)
and $\psi(\sigma) = (0\,1)$ ($\sigma \notin A_4$): the triple $(S_4, \cdot, \circ')$ (with
opposite circle multiplication $a \circ' b := b \circ a$) fails the skew left brace law
$g \circ' (h k) = (g \circ' h) g^{-1} (g \circ' k)$, so neither $(S_4, \cdot, \circ')$ nor its
quotient by $H = \{1\}$ (which satisfies both $[S_4, \phi(H)] \le H$ and $H \trianglelefteq S_4$)
is a skew left brace. -/
theorem dot_circleOpp_not_brace_s4 :
    ∃ (ψ : AbelianMap (Equiv.Perm (Fin 4)) (Equiv.Perm (Fin 4)))
      (g h k : Equiv.Perm (Fin 4)),
      commutatorPhiLe ψ ⊥ ∧ (⊥ : Subgroup (Equiv.Perm (Fin 4))).Normal ∧
      ψ.circleMul (h * k) g ≠
        ψ.circleMul h g * g⁻¹ * ψ.circleMul k g := by
  let ψ : AbelianMap (Equiv.Perm (Fin 4)) (Equiv.Perm (Fin 4)) :=
    { toFun := fun σ ↦ if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap 0 1
      map_one' := by simp
      map_mul' := fun σ τ ↦ by
        rw [map_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
        · rw [h1, h2]; decide
      comm' := fun σ τ ↦ by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
        simp [h1, h2] }
  refine ⟨ψ, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1,
    Equiv.swap 0 1 * Equiv.swap 1 3, ?_, inferInstance, ?_⟩
  · intro g h hh
    rw [Subgroup.mem_bot.mp hh, ψ.phi_one, mul_one, mul_inv_cancel, inv_one]
    exact Subgroup.one_mem _
  · decide

/-- Joint intended-domain non-vacuity check on the non-abelian dihedral group $D_4$ (and
$D_4 \times D_4$) exhibiting all three distinct ideal regimes:
1. $H = \mathrm{fix}(\psi) = \langle r s \rangle$ satisfies $[D_4, \phi(H)] \le H$ and is not
   normal in $D_4$;
2. $H = \ker(\psi) = \langle r^2, s \rangle$ satisfies both $[D_4, \phi(H)] \le H$ and
   $H \trianglelefteq D_4$;
3. On $D_4 \times D_4$ with `d4ProdAbelianMap`, $H = D_4 \times \{1\}$ is normal and fails
   $[G, \phi(H)] \le H$. -/
theorem nonvacuity_d4_theorems_AB :
    (commutatorPhiLe d4AbelianMap d4AbelianMap.fixedSubgroup ∧
      ¬ d4AbelianMap.fixedSubgroup.Normal) ∧
    (commutatorPhiLe d4AbelianMap d4AbelianMap.toMonoidHom.ker ∧
      d4AbelianMap.toMonoidHom.ker.Normal) ∧
    ((fstSubgroup (DihedralGroup 4) (DihedralGroup 4)).Normal ∧
      ¬ commutatorPhiLe d4ProdAbelianMap (fstSubgroup (DihedralGroup 4) (DihedralGroup 4))) := by
  refine ⟨⟨commutatorPhiLe_fixedSubgroup d4AbelianMap, ?_⟩,
    ⟨commutatorPhiLe_ker d4AbelianMap, MonoidHom.normal_ker _⟩,
    ⟨instNormalFstSubgroup _ _, ?_⟩⟩
  · intro hN
    have hZ := (normal_fixedSubgroup_iff_le_center d4AbelianMap).mp hN
    have hmem : (DihedralGroup.r 1 * DihedralGroup.sr 0 : DihedralGroup 4) ∈
        d4AbelianMap.fixedSubgroup := by
      rw [d4AbelianMap_fixedSubgroup_eq]
      exact Subgroup.subset_closure (Set.mem_singleton _)
    have hc := Subgroup.mem_center_iff.mp (hZ hmem) (DihedralGroup.r 1)
    revert hc
    decide
  · intro hC
    have hc := hC (1, DihedralGroup.r 1) (DihedralGroup.sr 0, 1) rfl
    rw [mem_fstSubgroup] at hc
    revert hc
    decide

/-- Joint intended-domain non-vacuity check for both Yang--Baxter families on genuine non-abelian
groups ($D_4$ with `d4AbelianMap` and $C_8 \times S_4$ with `c8S4Alpha`, `c8S4Beta`), verifying
that both produce right non-degenerate solutions that are not left non-degenerate. -/
theorem nonvacuity_theorem_C :
    (YangBaxter.IsRightNondegenerateYBESolution (ybe1Map d4AbelianMap) ∧
      ¬ YangBaxter.IsLeftNondegenerateYBESolution (ybe1Map d4AbelianMap)) ∧
    (YangBaxter.IsRightNondegenerateYBESolution (ybe2Map c8S4Alpha c8S4Beta) ∧
      ¬ YangBaxter.IsLeftNondegenerateYBESolution (ybe2Map c8S4Alpha c8S4Beta)) := by
  have hidem : ∀ g : DihedralGroup 4, d4AbelianMap (d4AbelianMap g) = d4AbelianMap g := by decide
  refine ⟨⟨isRightNondegenerateYBESolution_ybe1Map d4AbelianMap hidem, ?_⟩,
    ⟨isRightNondegenerateYBESolution_ybe2Map c8S4Alpha c8S4Beta, ?_⟩⟩
  · rw [isLeftNondegenerateYBESolution_ybe1Map_iff d4AbelianMap hidem]
    intro hfpf
    have h1 := hfpf (DihedralGroup.r 1 * DihedralGroup.sr 0) (by decide)
    revert h1
    decide
  · rw [isLeftNondegenerateYBESolution_ybe2Map_iff]
    intro hsub
    have h01 : (Multiplicative.ofAdd (0 : ZMod 8)) = Multiplicative.ofAdd (1 : ZMod 8) :=
      Subsingleton.elim _ _
    revert h01
    decide

end CounterexamplesAndWitnesses

end Papers.arxiv_2501_17624
