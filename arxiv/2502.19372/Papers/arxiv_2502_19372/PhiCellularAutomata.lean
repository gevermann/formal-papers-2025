module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tawfiq Hamed, Mohammad Saleh, "On Cellular
   Automata", arXiv:2502.19372v1, https://arxiv.org/abs/2502.19372. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Generalized

/-!
# $\phi$-Cellular Automata, Pullbacks, Quotient Factorization, and Uniform Curtis–Hedlund

This module formalizes Sections 3–6 of Tawfiq Hamed and Mohammad Saleh, *"On Cellular Automata"*
(`arXiv:2502.19372v1`), covering classical cellular automata over groups, generalized
$\phi$-cellular automata $\tau : A^G \to A^H$ for group homomorphisms $\phi : H \to^\star G$,
contravariant pullback functoriality $\phi^\star$, quotient-kernel factorization through
$H / \ker(\phi)$, and the Uniform Curtis–Hedlund Theorem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_19372.IsCellularAutomaton`,
  `Papers.arxiv_2502_19372.isCellularAutomaton_def`,
  `Papers.arxiv_2502_19372.isCellularAutomaton_iff`: classical cellular automata over a group `G`
  and alphabet `A` via finite memory sets and local defining maps.
* `Papers.arxiv_2502_19372.isCellularAutomaton_iff_isPhiCellularAutomaton_id`: equivalence
  between classical cellular automata on `G → A` and `MonoidHom.id G`-cellular automata.
* `Papers.arxiv_2502_19372.phiCellularAutomaton_equivariant`,
  `Papers.arxiv_2502_19372.phiCellularAutomaton_continuous`,
  `Papers.arxiv_2502_19372.phiCellularAutomaton_memorySet_iff_const_on_cylinder`:
  $\phi$-equivariance, prodiscrete continuity, and cylinder constancy of $x \mapsto \tau(x)(1_H)$
  for $\phi$-cellular automata.
* `Papers.arxiv_2502_19372.pullbackCA_isPhiCellularAutomaton`,
  `Papers.arxiv_2502_19372.pullbackCA_eq_iff`,
  `Papers.arxiv_2502_19372.pullbackCA_comp`,
  `Papers.arxiv_2502_19372.injective_pullbackCA_iff_surjective`,
  `Papers.arxiv_2502_19372.surjective_pullbackCA_iff_injective`: pullback
  $\phi^\star(x) = x \circ \phi$ as a $\phi$-cellular automaton, faithfulness, contravariant
  composition, and duality between injectivity and surjectivity.
* `Papers.arxiv_2502_19372.hom_quotient_factorization`,
  `Papers.arxiv_2502_19372.phiCellularAutomaton_factorization`: canonical quotient factorization
  of group homomorphisms through $G / \ker(\phi)$ and decomposition of any $\phi$-cellular
  automaton $\tau : A^G \to A^H$ into a $\psi_2$-cellular automaton
  $\tau_2 : A^G \to A^{H/\ker\phi}$ followed by a $\psi_1$-cellular automaton
  $\tau_1 : A^{H/\ker\phi} \to A^H$.
* `Papers.arxiv_2502_19372.uniform_curtis_hedlund`: the Uniform Curtis–Hedlund Theorem
  characterizing $\phi$-cellular automata as uniformly continuous $\phi$-equivariant maps with
  respect to the prodiscrete uniform structures.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.19372v1`, Sections 3–6),
delegating reusable generalized cellular automaton infrastructure to
`PaperLib.Dynamics.CellularAutomaton.Generalized`:

- Section 3, Definition 9: `IsCellularAutomaton`, `isCellularAutomaton_def`,
  `isCellularAutomaton_iff`.
- Section 4, Definition 12 and line 220 remark: `Dynamics.IsPhiCellularAutomaton`
  and `isCellularAutomaton_iff_isPhiCellularAutomaton_id`.
- Section 4, Lemma 13: `phiCellularAutomaton_equivariant`.
- Section 4, Lemma 14: `phiCellularAutomaton_continuous`.
- Section 4, Lemma 15: `phiCellularAutomaton_memorySet_iff_const_on_cylinder`.
- Section 4, Equation (1) and Lemma 16:
  `pullbackCA_isPhiCellularAutomaton`, `pullbackCA_eq_iff`, `pullbackCA_comp`,
  `injective_pullbackCA_iff_surjective`, `surjective_pullbackCA_iff_injective`.
- Section 5, Proposition 17: `hom_quotient_factorization`.
- Section 5, Theorem 18: `phiCellularAutomaton_factorization`.
- Section 6, Theorem 19: `uniform_curtis_hedlund`.

## Formalization notes

In `main.tex`, Section 5 (proof of Theorem 18,
line 284) writes $(\psi_2 \circ \psi_1)^\star = \tau$ to conclude the proof, whereas
$(\psi_2 \circ \psi_1)^\star = \phi^\star$ is only the pullback of $\phi$ and need not equal an
arbitrary $\phi$-cellular automaton $\tau$ (for instance, for $H = G$, $\phi = \mathrm{id}_G$, and
any nontrivial classical cellular automaton $\tau \neq \mathrm{id}_{A^G}$). The theorem statement
itself holds by factoring $\tau = \psi_1^\star \circ \tau_2$, where $\psi_1 : H \to H / \ker(\phi)$
is the quotient epimorphism, $\psi_2 : H / \ker(\phi) \to G$ is the induced monomorphism, and
$\tau_2 : A^G \to A^{H / \ker(\phi)}$ is the $\psi_2$-cellular automaton defined via the same
memory set and local rule as $\tau$.
-/

public section

namespace Papers.arxiv_2502_19372

/-! ### Section 3: Classical cellular automata over groups -/

section ClassicalCA

/-- A map `τ : (G → A) → (G → A)` is a **cellular automaton** over a group `G` and alphabet `A`
if there exist a finite memory set `S : Finset G` and a local defining map `μ : (S → A) → A`
such that `τ x g = μ (fun s : S ↦ Dynamics.shiftAction g⁻¹ x s.1)` for all `x : G → A` and
`g : G`. -/
@[expose]
def IsCellularAutomaton {A G : Type*} [Group G] (τ : (G → A) → (G → A)) : Prop :=
  ∃ (S : Finset G) (μ : (S → A) → A),
    ∀ (x : G → A) (g : G), τ x g = μ (fun s : S ↦ Dynamics.shiftAction g⁻¹ x s.1)

/-- Definitional expansion of `IsCellularAutomaton`. -/
theorem isCellularAutomaton_def {A G : Type*} [Group G] (τ : (G → A) → (G → A)) :
    IsCellularAutomaton τ =
      (∃ (S : Finset G) (μ : (S → A) → A),
        ∀ (x : G → A) (g : G), τ x g = μ (fun s : S ↦ Dynamics.shiftAction g⁻¹ x s.1)) := rfl

/-- Logical characterization of `IsCellularAutomaton`. -/
@[simp, grind =]
theorem isCellularAutomaton_iff {A G : Type*} [Group G] {τ : (G → A) → (G → A)} :
    IsCellularAutomaton τ ↔
      ∃ (S : Finset G) (μ : (S → A) → A),
        ∀ (x : G → A) (g : G), τ x g = μ (fun s : S ↦ Dynamics.shiftAction g⁻¹ x s.1) := Iff.rfl

/-- A classical cellular automaton on `G → A` is equivalent to a `MonoidHom.id G`-cellular
automaton. -/
theorem isCellularAutomaton_iff_isPhiCellularAutomaton_id {A G : Type*} [Group G]
    (τ : (G → A) → (G → A)) :
    IsCellularAutomaton τ ↔ Dynamics.IsPhiCellularAutomaton (MonoidHom.id G) τ := by
  rw [isCellularAutomaton_iff, Dynamics.isPhiCellularAutomaton_iff]
  simp only [Dynamics.hasPhiMemorySet_iff, MonoidHom.id_apply]

end ClassicalCA

/-! ### Section 4: $\phi$-Cellular automata, cylinder constancy, and pullbacks -/

section PhiCA

/-- Every $\phi$-cellular automaton is $\phi$-equivariant. -/
theorem phiCellularAutomaton_equivariant {A G H : Type*} [Group G] [Group H]
    {φ : H →* G} {τ : (G → A) → (H → A)} (hτ : Dynamics.IsPhiCellularAutomaton φ τ) :
    Dynamics.IsPhiEquivariant φ τ :=
  hτ.isPhiEquivariant

/-- Every $\phi$-cellular automaton is continuous for the prodiscrete topologies on `G → A` and
`H → A`. -/
theorem phiCellularAutomaton_continuous {A G H : Type*} [Group G] [Group H]
    [TopologicalSpace A] [DiscreteTopology A]
    {φ : H →* G} {τ : (G → A) → (H → A)} (hτ : Dynamics.IsPhiCellularAutomaton φ τ) :
    Continuous τ :=
  hτ.continuous

/-- A $\phi$-equivariant map `τ : (G → A) → (H → A)` has finite memory set `S` if and only if
`x ↦ τ x 1` is constant on every cylinder neighborhood `Dynamics.cylinderNeighborhood x S`. -/
theorem phiCellularAutomaton_memorySet_iff_const_on_cylinder {A G H : Type*} [Group G] [Group H]
    [Nonempty A] {φ : H →* G} {τ : (G → A) → (H → A)}
    (hEq : Dynamics.IsPhiEquivariant φ τ) (S : Finset G) :
    Dynamics.HasPhiMemorySet φ τ S ↔
      ∀ x : G → A, ∀ y ∈ Dynamics.cylinderNeighborhood x S, τ y 1 = τ x 1 :=
  Dynamics.hasPhiMemorySet_iff_eval_one_const_on_cylinder hEq S

/-- For every group homomorphism `φ : H →* G`, the pullback map `Dynamics.phiPullback φ` is a
$\phi$-cellular automaton. -/
theorem pullbackCA_isPhiCellularAutomaton {A G H : Type*} [Group G] [Group H] (φ : H →* G) :
    Dynamics.IsPhiCellularAutomaton φ (Dynamics.phiPullback (A := A) φ) :=
  Dynamics.isPhiCellularAutomaton_phiPullback φ

/-- Over a nontrivial alphabet `A`, pullback is injective on homomorphisms:
`Dynamics.phiPullback (A := A) φ = Dynamics.phiPullback ψ ↔ φ = ψ`. -/
theorem pullbackCA_eq_iff {A G H : Type*} [Group G] [Group H] [Nontrivial A] {φ ψ : H →* G} :
    Dynamics.phiPullback (A := A) φ = Dynamics.phiPullback ψ ↔ φ = ψ :=
  Dynamics.phiPullback_eq_iff

/-- Contravariant functoriality of pullback: for `φ : K →* H` and `ψ : H →* G`,
`Dynamics.phiPullback (A := A) (ψ.comp φ) = Dynamics.phiPullback φ ∘ Dynamics.phiPullback ψ`. -/
theorem pullbackCA_comp {A G H K : Type*} [Group G] [Group H] [Group K]
    (φ : K →* H) (ψ : H →* G) :
    Dynamics.phiPullback (A := A) (ψ.comp φ) =
      Dynamics.phiPullback φ ∘ Dynamics.phiPullback ψ :=
  Dynamics.phiPullback_comp ψ φ

/-- Over a nontrivial alphabet `A`, `Dynamics.phiPullback (A := A) φ` is injective if and only if
`φ` is surjective. -/
theorem injective_pullbackCA_iff_surjective {A G H : Type*} [Group G] [Group H] [Nontrivial A]
    (φ : H →* G) :
    Function.Injective (Dynamics.phiPullback (A := A) φ) ↔ Function.Surjective φ :=
  Dynamics.injective_phiPullback_iff_surjective φ

/-- Over a nontrivial alphabet `A`, `Dynamics.phiPullback (A := A) φ` is surjective if and only if
`φ` is injective. -/
theorem surjective_pullbackCA_iff_injective {A G H : Type*} [Group G] [Group H] [Nontrivial A]
    (φ : H →* G) :
    Function.Surjective (Dynamics.phiPullback (A := A) φ) ↔ Function.Injective φ :=
  Dynamics.surjective_phiPullback_iff_injective φ

end PhiCA

/-! ### Section 5: Quotient factorization of homomorphisms and $\phi$-cellular automata -/

section Factorization

/-- Every group homomorphism `φ : G →* H` factors through the quotient `G ⧸ φ.ker` via the
canonical quotient epimorphism `QuotientGroup.mk' φ.ker` and the injective homomorphism
`QuotientGroup.kerLift φ`, with `(G ⧸ φ.ker) ≃* φ.range`. -/
theorem hom_quotient_factorization {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    Function.Injective (QuotientGroup.kerLift φ) ∧
      (QuotientGroup.kerLift φ).comp (QuotientGroup.mk' φ.ker) = φ ∧
      Nonempty ((G ⧸ φ.ker) ≃* φ.range) :=
  ⟨QuotientGroup.kerLift_injective φ,
    MonoidHom.ext (QuotientGroup.kerLift_mk φ),
    ⟨QuotientGroup.quotientKerEquivRange φ⟩⟩

/-- Any $\phi$-cellular automaton `τ : (G → A) → (H → A)` factors as `τ₁ ∘ τ₂` through the
quotient group `H ⧸ φ.ker`, where `ψ₁ : H →* H ⧸ φ.ker` is surjective,
`ψ₂ : (H ⧸ φ.ker) →* G` is injective with `ψ₂.comp ψ₁ = φ`, `τ₁` is a `ψ₁`-cellular automaton,
and `τ₂` is a `ψ₂`-cellular automaton. -/
theorem phiCellularAutomaton_factorization {A G H : Type*} [Group G] [Group H]
    {φ : H →* G} {τ : (G → A) → (H → A)} (hτ : Dynamics.IsPhiCellularAutomaton φ τ) :
    ∃ (ψ₁ : H →* H ⧸ φ.ker) (ψ₂ : (H ⧸ φ.ker) →* G)
      (τ₁ : ((H ⧸ φ.ker) → A) → (H → A)) (τ₂ : (G → A) → ((H ⧸ φ.ker) → A)),
      Function.Surjective ψ₁ ∧
      Function.Injective ψ₂ ∧
      ψ₂.comp ψ₁ = φ ∧
      Dynamics.IsPhiCellularAutomaton ψ₁ τ₁ ∧
      Dynamics.IsPhiCellularAutomaton ψ₂ τ₂ ∧
      τ = τ₁ ∘ τ₂ := by
  obtain ⟨τ₂, hτ₂, hcomp⟩ := hτ.exists_quotient_factorization
  exact ⟨QuotientGroup.mk' φ.ker, QuotientGroup.kerLift φ,
    Dynamics.phiPullback (A := A) (QuotientGroup.mk' φ.ker), τ₂,
    QuotientGroup.mk'_surjective φ.ker,
    QuotientGroup.kerLift_injective φ,
    MonoidHom.ext (QuotientGroup.kerLift_mk φ),
    Dynamics.isPhiCellularAutomaton_phiPullback (QuotientGroup.mk' φ.ker),
    hτ₂, hcomp⟩

end Factorization

/-! ### Section 6: Uniform Curtis–Hedlund Theorem -/

section UniformCurtisHedlund

/-- **Uniform Curtis–Hedlund Theorem for $\phi$-cellular automata**: over a nonempty discrete
uniform alphabet `A`, a map `τ : (G → A) → (H → A)` is a $\phi$-cellular automaton if and only
if `τ` is uniformly continuous (for the prodiscrete uniformities) and $\phi$-equivariant. -/
theorem uniform_curtis_hedlund {A G H : Type*} [Group G] [Group H]
    [Nonempty A] [UniformSpace A] [DiscreteUniformity A]
    (φ : H →* G) (τ : (G → A) → (H → A)) :
    Dynamics.IsPhiCellularAutomaton φ τ ↔
      UniformContinuous τ ∧ Dynamics.IsPhiEquivariant φ τ :=
  Dynamics.isPhiCellularAutomaton_iff_uniformContinuous_and_isPhiEquivariant φ τ

end UniformCurtisHedlund

end Papers.arxiv_2502_19372
