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
public import Papers.arxiv_2502_19372.Preliminaries

/-!
# Linear $\phi$-Cellular Automata, Circulant Coverings, Counterexamples, and Witnesses

This module formalizes Sections 7 and 8 of Tawfiq Hamed and Mohammad Saleh, *"On Cellular
Automata"* (`arXiv:2502.19372v1`), together with compiling counterexamples on genuine carriers for
four mathematical discrepancies in the compiled source and concrete intended-domain non-vacuity
witnesses.

## Main declarations

* `Papers.arxiv_2502_19372.linear_phiCellularAutomaton_iff_linear_localMap`,
  `Papers.arxiv_2502_19372.hasPhiMemorySet_isLinearMap_iff_exists`: equivalence between
  $\mathbb{K}$-linearity of a $\phi$-cellular automaton and $\mathbb{K}$-linearity of its local
  defining map.
* `Papers.arxiv_2502_19372.eval_one_uniformContinuous_of_isPhiCellularAutomaton`,
  `Papers.arxiv_2502_19372.eval_one_continuousAt_of_continuousAt`: repaired regularity of the
  evaluation map $x \mapsto \tau(x)(1_H)$ under $\phi$-cellular automaton or continuity-at-$x_0$
  hypotheses.
* `Papers.arxiv_2502_19372.linear_curtis_hedlund`: 4-way Linear Curtis–Hedlund Theorem for
  $\phi$-equivariant $\mathbb{K}$-linear maps.
* `Papers.arxiv_2502_19372.quotientCirculantHom`,
  `Papers.arxiv_2502_19372.quotientCirculantHom_apply`,
  `Papers.arxiv_2502_19372.inv_quotientImage_eq_self`,
  `Papers.arxiv_2502_19372.one_notMem_quotientImage`,
  `Papers.arxiv_2502_19372.isCoveringMap_quotientCirculantHom`,
  `Papers.arxiv_2502_19372.isGraphCovering_quotientCirculantHom`,
  `Papers.arxiv_2502_19372.isNFoldCoveringMap_quotientCirculantHom`,
  `Papers.arxiv_2502_19372.isNFoldCoveringMap_fintype_quotientCirculantHom`: repaired quotient
  circulant graph homomorphism, covering map, Angluin–Gardiner local-bijection covering, and
  $|N|$-fold covering theorems.
* `Papers.arxiv_2502_19372.exists_injective_phiCA_of_monoidHom_covering`,
  `Papers.arxiv_2502_19372.exists_injective_quotient_phiCA`: repaired existence of injective
  $\phi$-cellular automata induced by group-homomorphism coverings of circulant graphs.
* `Papers.arxiv_2502_19372.counterexample_eval_one_not_uniformContinuous`,
  `Papers.arxiv_2502_19372.counterexample_quotient_circulant_not_graphHom`,
  `Papers.arxiv_2502_19372.counterexample_coveringMap_shift_not_monoidHom`,
  `Papers.arxiv_2502_19372.counterexample_identityPreserving_angluinCovering_not_monoidHom`,
  `Papers.arxiv_2502_19372.counterexample_section5_proof_step_pullback_ne`: compiling
  counterexamples for the four source-paper discrepancies on genuine carriers satisfying all
  standing assumptions.
* `Papers.arxiv_2502_19372.witness_quotient_circulant_covering_and_injective_phiCA`,
  `Papers.arxiv_2502_19372.witness_linear_phiCA_over_finite_cyclic`: concrete intended-domain
  non-vacuity witnesses on finite cyclic groups and finite alphabets.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.19372v1`), Sections 7 and 8:

* Section 7, Proposition 21:
  `linear_phiCellularAutomaton_iff_linear_localMap` and `hasPhiMemorySet_isLinearMap_iff_exists`.
* Section 7, repaired Lemma 22:
  `eval_one_uniformContinuous_of_isPhiCellularAutomaton` and
  `eval_one_continuousAt_of_continuousAt`.
* Section 7, Theorem 23: `linear_curtis_hedlund`.
* Section 8, repaired Lemma 24: `quotientCirculantHom`,
  `quotientCirculantHom_apply`, `inv_quotientImage_eq_self`, `one_notMem_quotientImage`,
  `isCoveringMap_quotientCirculantHom`, and `isGraphCovering_quotientCirculantHom`.
* Section 8, Corollary 25: `isNFoldCoveringMap_quotientCirculantHom` and
  `isNFoldCoveringMap_fintype_quotientCirculantHom`.
* Section 8, repaired Theorem 26: `exists_injective_phiCA_of_monoidHom_covering`
  and `exists_injective_quotient_phiCA`.

## Formalization notes

Four mathematical discrepancies in `main.tex` are documented and
refuted by compiling Lean counterexamples on genuine carriers:

1. **Section 7, Lemma 22 (lines 368–372)**: states that for any map
   $\tau : A^G \to A^H$, $f_\tau(x) = \tau(x)(1)$ is uniformly continuous, whereas the proof
   (line 374) implicitly assumes a finite memory set $\Omega \subset G$. For
   $G = H = \mathrm{Multiplicative}(\mathbb{Z})$ and any nontrivial discrete uniform alphabet $A$,
   `counterexample_eval_one_not_uniformContinuous` constructs $\tau$ for which $f_\tau$ is not
   uniformly continuous. Repaired in `eval_one_uniformContinuous_of_isPhiCellularAutomaton` and
   `eval_one_continuousAt_of_continuousAt`.
2. **Section 8, Lemma 24 (lines 416–418)**: states that for any cyclic group $G$
   and normal subgroup $N \trianglelefteq G$, the quotient map $\psi : G \to G/N$ is a graph
   homomorphism $\mathrm{C}_G \to \mathrm{C}_{G/N}$. When the connection set $S$ meets $N$,
   adjacent vertices $1$ and $s \in S \cap N$ collapse to the same vertex in $G/N$, violating
   irreflexivity of simple graphs (`counterexample_quotient_circulant_not_graphHom` on
   $\mathbb{Z}_4 / \langle 2 \rangle$). Moreover, Angluin–Gardiner local bijectivity requires
   $s_1^{-1} s_2 \in N \implies s_1 = s_2$ for $s_1, s_2 \in S$. Repaired in
   `quotientCirculantHom`, `isCoveringMap_quotientCirculantHom`, and
   `isGraphCovering_quotientCirculantHom`.
3. **Section 8, Theorem 26 (lines 440–442)**: claims that any graph covering map
   $\phi : \mathrm{C}_H \to \mathrm{C}_G$ induces an injective $\phi$-cellular automaton, asserting
   in the proof (line 444) that $\phi$ is a group homomorphism by Lemma 24. Graph
   covering maps between finite connected symmetric loop-free circulant graphs need not be group
   homomorphisms, even when bijective (`counterexample_coveringMap_shift_not_monoidHom` on $C_4$)
   or when identity-preserving and $2$-fold Angluin–Gardiner covering
   (`counterexample_identityPreserving_angluinCovering_not_monoidHom` on $C_{10} \to K_5$). Repaired
   in `exists_injective_phiCA_of_monoidHom_covering` and `exists_injective_quotient_phiCA`.
4. **Section 5, Theorem 18 proof step (line 284)**: claims $(\psi_2 \circ \psi_1)^\star = \tau$ in
   the quotient factorization of an arbitrary $\phi$-cellular automaton $\tau$, whereas
   $(\psi_2 \circ \psi_1)^\star = \phi^\star$ is only the pullback of $\phi$
   (`counterexample_section5_proof_step_pullback_ne` on $\mathrm{Multiplicative}(\mathbb{Z})$ with
   $\varphi = \mathrm{id}$ and the right-neighbor shift).
-/

public section

namespace Papers.arxiv_2502_19372

open scoped Pointwise

/-! ### Section 7: Linear $\phi$-cellular automata and Linear Curtis–Hedlund Theorem -/

section LinearPhiCA

/-- A $\phi$-cellular automaton `τ : (G → V) → (H → V)` with finite memory set `S : Finset G` and
local defining map `μ : (S → V) → V` is `𝕂`-linear if and only if `μ` is `𝕂`-linear. -/
theorem linear_phiCellularAutomaton_iff_linear_localMap
    (𝕂 : Type*) [Field 𝕂] {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module 𝕂 V] {φ : H →* G} {τ : (G → V) → (H → V)}
    {S : Finset G} (μ : (S → V) → V)
    (hτ : ∀ (x : G → V) (h : H), τ x h = μ (fun s : S ↦ Dynamics.shiftAction (φ h⁻¹) x s.1)) :
    IsLinearMap 𝕂 τ ↔ IsLinearMap 𝕂 μ := by
  classical
  constructor
  · intro hLin
    let ext : (S → V) → (G → V) := fun p g ↦ if hg : g ∈ S then p ⟨g, hg⟩ else 0
    have hext_eval : ∀ p : S → V, τ (ext p) 1 = μ p := by
      intro p
      rw [hτ (ext p) 1]
      congr 1
      funext s
      simp [ext, s.2]
    have hext_add : ∀ p q : S → V, ext (p + q) = ext p + ext q := by
      intro p q
      funext g
      by_cases hg : g ∈ S <;> simp [ext, hg]
    have hext_smul : ∀ (k : 𝕂) (p : S → V), ext (k • p) = k • ext p := by
      intro k p
      funext g
      by_cases hg : g ∈ S <;> simp [ext, hg]
    refine {
      map_add := fun p q ↦ by
        rw [← hext_eval (p + q), ← hext_eval p, ← hext_eval q, hext_add, hLin.map_add, Pi.add_apply]
      map_smul := fun k p ↦ by
        rw [← hext_eval (k • p), ← hext_eval p, hext_smul, hLin.map_smul, Pi.smul_apply]
    }
  · intro hμ
    refine {
      map_add := fun x y ↦ funext fun h ↦ by
        rw [hτ (x + y) h, Pi.add_apply, hτ x h, hτ y h, ← hμ.map_add]
        congr 1
      map_smul := fun k x ↦ funext fun h ↦ by
        rw [hτ (k • x) h, Pi.smul_apply, hτ x h, ← hμ.map_smul]
        congr 1
    }

/-- Existential characterization: a $\phi$-cellular automaton `τ` with memory set `S` is
`𝕂`-linear if and only if it is induced by a `𝕂`-linear map `μ : (S → V) →ₗ[𝕂] V`. -/
theorem hasPhiMemorySet_isLinearMap_iff_exists
    (𝕂 : Type*) [Field 𝕂] {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module 𝕂 V] {φ : H →* G} {τ : (G → V) → (H → V)}
    {S : Finset G} (hMem : Dynamics.HasPhiMemorySet φ τ S) :
    IsLinearMap 𝕂 τ ↔
      ∃ μ : (S → V) →ₗ[𝕂] V, ∀ (x : G → V) (h : H),
        τ x h = μ (fun s : S ↦ Dynamics.shiftAction (φ h⁻¹) x s.1) :=
  Dynamics.hasPhiMemorySet_isLinearMap_iff 𝕂 hMem

/-- For any $\phi$-cellular automaton `τ : (G → A) → (H → A)` over a discrete uniform alphabet `A`,
the identity-coordinate evaluation `x ↦ τ x 1` is uniformly continuous. -/
theorem eval_one_uniformContinuous_of_isPhiCellularAutomaton
    {A G H : Type*} [Group G] [Group H] [UniformSpace A] [DiscreteUniformity A]
    {φ : H →* G} {τ : (G → A) → (H → A)} (hτ : Dynamics.IsPhiCellularAutomaton φ τ) :
    UniformContinuous (fun x : G → A ↦ τ x 1) :=
  Dynamics.uniformContinuous_eval_one_of_isPhiCellularAutomaton hτ

/-- If `τ : (G → A) → (H → A)` is continuous at `x₀` in the prodiscrete topology, then the
identity-coordinate evaluation `x ↦ τ x 1` is continuous at `x₀`. -/
theorem eval_one_continuousAt_of_continuousAt
    {A G H : Type*} [One H] [TopologicalSpace A]
    {τ : (G → A) → (H → A)} {x₀ : G → A} (hτ : ContinuousAt τ x₀) :
    ContinuousAt (fun x : G → A ↦ τ x 1) x₀ :=
  (continuous_apply (1 : H)).continuousAt.comp hτ

/-- **Linear Curtis–Hedlund Theorem**: for a $\phi$-equivariant, `𝕂`-linear map
`τ : (G → V) → (H → V)` over a discrete uniform vector space `V`, linear $\phi$-cellularity,
uniform continuity, continuity, and continuity at `0` are equivalent. -/
theorem linear_curtis_hedlund
    (𝕂 : Type*) [Field 𝕂] {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module 𝕂 V] [UniformSpace V] [DiscreteUniformity V]
    (φ : H →* G) (τ : (G → V) → (H → V))
    (hEq : Dynamics.IsPhiEquivariant φ τ) (hLin : IsLinearMap 𝕂 τ) :
    List.TFAE [
      Dynamics.IsLinearPhiCellularAutomaton 𝕂 φ τ,
      UniformContinuous τ,
      Continuous τ,
      ContinuousAt τ 0
    ] :=
  Dynamics.isLinearPhiCellularAutomaton_tfae 𝕂 φ τ hEq hLin

end LinearPhiCA

/-! ### Section 8: Covering $\phi$-cellular automata over circulant graphs -/

section CoveringPhiCA

/-- If a connection set `S : Set G` is symmetric (`S⁻¹ = S`), its image under `QuotientGroup.mk' N`
is also symmetric. -/
theorem inv_quotientImage_eq_self {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {S : Set G} (hinv : S⁻¹ = S) :
    ((QuotientGroup.mk' N) '' S)⁻¹ = (QuotientGroup.mk' N) '' S := by
  ext q
  simp only [Set.mem_inv, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hsq⟩
    refine ⟨s⁻¹, ?_, ?_⟩
    · rw [← hinv, Set.mem_inv, inv_inv]
      exact hs
    · rw [map_inv, hsq, inv_inv]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s⁻¹, ?_, map_inv (QuotientGroup.mk' N) s⟩
    rw [← hinv, Set.mem_inv, inv_inv]
    exact hs

/-- If `S : Set G` is disjoint from `N`, the identity element of `G ⧸ N` does not belong to the
projected connection set `(QuotientGroup.mk' N) '' S`. -/
theorem one_notMem_quotientImage {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {S : Set G} (hdisj : Disjoint S (N : Set G)) :
    (1 : G ⧸ N) ∉ (QuotientGroup.mk' N) '' S := by
  rintro ⟨s, hs, hs1⟩
  have hsN : s ∈ N := (QuotientGroup.ker_mk' N) ▸ (MonoidHom.mem_ker.mpr hs1)
  exact Set.disjoint_left.mp hdisj hs hsN

/-- When `Disjoint S (N : Set G)`, the canonical quotient homomorphism `QuotientGroup.mk' N`
induces a graph homomorphism from `circulantGraph S` to the quotient circulant graph on `G ⧸ N`
with connection set `(QuotientGroup.mk' N) '' S`. -/
@[expose]
def quotientCirculantHom {G : Type*} [Group G] [IsCyclic G]
    (N : Subgroup G) [N.Normal] (S : Set G) (hdisj : Disjoint S (N : Set G)) :
    circulantGraph S →g
      @circulantGraph (G ⧸ N) _ (cyclic_quotient N) ((QuotientGroup.mk' N) '' S) where
  toFun := QuotientGroup.mk' N
  map_rel' := by
    intro u v hadj
    rw [circulantGraph_adj] at hadj
    rcases hadj with ⟨_, huv | hvu⟩
    · have hne : QuotientGroup.mk' N u ≠ QuotientGroup.mk' N v := by
        intro heq
        have hker : u⁻¹ * v ∈ N := by
          rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
        exact Set.disjoint_left.mp hdisj huv hker
      refine (@circulantGraph_adj (G ⧸ N) _ (cyclic_quotient N)
        ((QuotientGroup.mk' N) '' S) (QuotientGroup.mk' N u) (QuotientGroup.mk' N v)).mpr
        ⟨hne, Or.inl ?_⟩
      rw [← map_inv, ← map_mul]
      exact Set.mem_image_of_mem _ huv
    · have hne : QuotientGroup.mk' N u ≠ QuotientGroup.mk' N v := by
        intro heq
        have hker : v⁻¹ * u ∈ N := by
          rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
        exact Set.disjoint_left.mp hdisj hvu hker
      refine (@circulantGraph_adj (G ⧸ N) _ (cyclic_quotient N)
        ((QuotientGroup.mk' N) '' S) (QuotientGroup.mk' N u) (QuotientGroup.mk' N v)).mpr
        ⟨hne, Or.inr ?_⟩
      rw [← map_inv, ← map_mul]
      exact Set.mem_image_of_mem _ hvu

/-- Pointwise evaluation of `quotientCirculantHom`. -/
@[simp, grind =]
theorem quotientCirculantHom_apply {G : Type*} [Group G] [IsCyclic G]
    (N : Subgroup G) [N.Normal] (S : Set G) (hdisj : Disjoint S (N : Set G)) (g : G) :
    quotientCirculantHom N S hdisj g = QuotientGroup.mk' N g := rfl

/-- When `Disjoint S (N : Set G)`, `quotientCirculantHom N S hdisj` is a surjective graph
homomorphism, i.e., a covering map. -/
theorem isCoveringMap_quotientCirculantHom {G : Type*} [Group G] [IsCyclic G]
    (N : Subgroup G) [N.Normal] (S : Set G) (hdisj : Disjoint S (N : Set G)) :
    IsCoveringMap (quotientCirculantHom N S hdisj) := by
  rw [isCoveringMap_iff]
  exact QuotientGroup.mk'_surjective N

/-- When `1 ∉ S`, `S⁻¹ = S`, `Disjoint S (N : Set G)`, and distinct elements of `S` lie in
distinct cosets of `N`, `quotientCirculantHom N S hdisj` is an Angluin–Gardiner graph covering. -/
theorem isGraphCovering_quotientCirculantHom {G : Type*} [Group G] [IsCyclic G]
    (N : Subgroup G) [N.Normal] (S : Set G) (hdisj : Disjoint S (N : Set G))
    (h1 : (1 : G) ∉ S) (hinv : S⁻¹ = S)
    (hcoset : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁⁻¹ * s₂ ∈ N → s₁ = s₂) :
    IsGraphCovering (quotientCirculantHom N S hdisj) := by
  let _ : IsCyclic (G ⧸ N) := cyclic_quotient N
  rw [isGraphCovering_iff]
  refine ⟨isCoveringMap_quotientCirculantHom N S hdisj, fun v ↦ ⟨?_, ?_⟩⟩
  · intro u₁ u₂ hu
    have hu' : (neighborMap (quotientCirculantHom N S hdisj) v u₁ : G ⧸ N) =
        neighborMap (quotientCirculantHom N S hdisj) v u₂ := congrArg Subtype.val hu
    rw [neighborMap_coe, neighborMap_coe, quotientCirculantHom_apply,
      quotientCirculantHom_apply] at hu'
    have hadj₁ : (cayleyGraph S).Adj v u₁.1 := by
      rw [← circulantGraph_def, ← SimpleGraph.mem_neighborSet]
      exact u₁.2
    have hadj₂ : (cayleyGraph S).Adj v u₂.1 := by
      rw [← circulantGraph_def, ← SimpleGraph.mem_neighborSet]
      exact u₂.2
    obtain ⟨s₁, hs₁, hv₁⟩ := (cayleyGraph_adj_iff_of_inv h1 hinv v u₁.1).mp hadj₁
    obtain ⟨s₂, hs₂, hv₂⟩ := (cayleyGraph_adj_iff_of_inv h1 hinv v u₂.1).mp hadj₂
    have hker : s₁⁻¹ * s₂ ∈ (QuotientGroup.mk' N).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have hvs : QuotientGroup.mk' N (v * s₁) = QuotientGroup.mk' N (v * s₂) :=
        hv₁ ▸ hv₂ ▸ hu'
      rw [map_mul, map_mul] at hvs
      rw [mul_left_cancel hvs, inv_mul_cancel]
    have hs12 : s₁ = s₂ := hcoset s₁ hs₁ s₂ hs₂ ((QuotientGroup.ker_mk' N).le hker)
    exact Subtype.ext (hv₁.trans (hs12 ▸ hv₂.symm))
  · intro w
    have hw_adj : (cayleyGraph ((QuotientGroup.mk' N) '' S)).Adj (QuotientGroup.mk' N v) w.1 := by
      rw [← circulantGraph_def, ← SimpleGraph.mem_neighborSet]
      exact w.2
    obtain ⟨s', hs', hws'⟩ := (cayleyGraph_adj_iff_of_inv
      (one_notMem_quotientImage N hdisj) (inv_quotientImage_eq_self N hinv)
      (QuotientGroup.mk' N v) w.1).mp hw_adj
    obtain ⟨s, hs, rfl⟩ := hs'
    have hadj : (circulantGraph S).Adj v (v * s) := by
      rw [circulantGraph_def]
      exact (cayleyGraph_adj_iff_of_inv h1 hinv v (v * s)).mpr ⟨s, hs, rfl⟩
    refine ⟨⟨v * s, hadj⟩, Subtype.ext ?_⟩
    simp only [neighborMap_coe, quotientCirculantHom_apply, map_mul, hws']

/-- When `N` is finite and `Disjoint S (N : Set G)`, `quotientCirculantHom N S hdisj` is a
`(Nat.card N)`-fold covering map. -/
theorem isNFoldCoveringMap_quotientCirculantHom {G : Type*} [Group G] [IsCyclic G]
    (N : Subgroup G) [N.Normal] [Finite N] (S : Set G) (hdisj : Disjoint S (N : Set G)) :
    IsNFoldCoveringMap (Nat.card N) (quotientCirculantHom N S hdisj) := by
  rw [isNFoldCoveringMap_iff]
  refine ⟨isCoveringMap_quotientCirculantHom N S hdisj, fun y ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
  let e : N ≃ {x : G // quotientCirculantHom N S hdisj x = QuotientGroup.mk' N g} :=
    { toFun := fun n ↦ ⟨g * n.1, by
        have hn : QuotientGroup.mk' N n.1 = 1 :=
          MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' N).ge n.2)
        simp only [quotientCirculantHom_apply, map_mul, hn, mul_one]⟩
      invFun := fun x ↦ ⟨g⁻¹ * x.1, by
        have hx : QuotientGroup.mk' N x.1 = QuotientGroup.mk' N g := x.2
        have hker : g⁻¹ * x.1 ∈ (QuotientGroup.mk' N).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hx, inv_mul_cancel]
        exact (QuotientGroup.ker_mk' N).le hker⟩
      left_inv := fun n ↦ Subtype.ext (inv_mul_cancel_left g n.1)
      right_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left g x.1) }
  exact ⟨(Equiv.finite_iff e).mp inferInstance, (Nat.card_congr e).symm⟩

/-- Finite-group version of `isNFoldCoveringMap_quotientCirculantHom` using `Fintype.card N`. -/
theorem isNFoldCoveringMap_fintype_quotientCirculantHom {G : Type*} [Group G] [IsCyclic G]
    [Fintype G] (N : Subgroup G) [N.Normal] [DecidablePred (· ∈ N)]
    (S : Set G) (hdisj : Disjoint S (N : Set G)) :
    IsNFoldCoveringMap (Fintype.card N) (quotientCirculantHom N S hdisj) := by
  rw [← Nat.card_eq_fintype_card]
  exact isNFoldCoveringMap_quotientCirculantHom N S hdisj

/-- If a group homomorphism `φ : H →* G` between cyclic groups induces a graph covering map
`ψ : circulantGraph S_H →g circulantGraph S_G`, then over any nontrivial alphabet `A`, the pullback
`Dynamics.phiPullback (A := A) φ` is an injective $\phi$-cellular automaton. -/
theorem exists_injective_phiCA_of_monoidHom_covering
    {A G H : Type*} [Group G] [IsCyclic G] [Group H] [IsCyclic H] [Nontrivial A]
    {S_H : Set H} {S_G : Set G} (φ : H →* G)
    (ψ : circulantGraph S_H →g circulantGraph S_G)
    (hψ_eq : ∀ h : H, ψ h = φ h) (hcov : IsCoveringMap ψ) :
    Dynamics.IsPhiCellularAutomaton φ (Dynamics.phiPullback (A := A) φ) ∧
      Function.Injective (Dynamics.phiPullback (A := A) φ) := by
  rw [isCoveringMap_iff] at hcov
  refine ⟨Dynamics.isPhiCellularAutomaton_phiPullback φ,
    (Dynamics.injective_phiPullback_iff_surjective (A := A) φ).mpr fun g ↦ ?_⟩
  obtain ⟨h, hh⟩ := hcov g
  exact ⟨h, (hψ_eq h).symm.trans hh⟩

/-- Corollary for quotient circulant coverings: for a normal subgroup `N` of a cyclic group `H`
disjoint from `S`, pullback along `QuotientGroup.mk' N` is an injective
`(QuotientGroup.mk' N)`-cellular automaton over any nontrivial alphabet `A`. -/
theorem exists_injective_quotient_phiCA
    {A H : Type*} [Group H] [IsCyclic H] [Nontrivial A]
    (N : Subgroup H) [N.Normal] (S : Set H) (hdisj : Disjoint S (N : Set H)) :
    Dynamics.IsPhiCellularAutomaton (QuotientGroup.mk' N)
        (Dynamics.phiPullback (A := A) (QuotientGroup.mk' N)) ∧
      Function.Injective (Dynamics.phiPullback (A := A) (QuotientGroup.mk' N)) := by
  have _ : IsCyclic (H ⧸ N) := cyclic_quotient N
  exact exists_injective_phiCA_of_monoidHom_covering (QuotientGroup.mk' N)
    (quotientCirculantHom N S hdisj) (quotientCirculantHom_apply N S hdisj)
    (isCoveringMap_quotientCirculantHom N S hdisj)

end CoveringPhiCA

/-! ### Private helper lemmas for finite cyclic groups and counterexamples -/

section PrivateHelpers

private lemma closure_eq_top_of_ofAdd_one_mem {n : ℕ} [NeZero n]
    {S : Set (Multiplicative (ZMod n))} (h1 : Multiplicative.ofAdd (1 : ZMod n) ∈ S) :
    Subgroup.closure S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
  have ha : Multiplicative.ofAdd a = (Multiplicative.ofAdd (1 : ZMod n)) ^ a.val := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [ha]
  exact Subgroup.pow_mem (Subgroup.closure S) (Subgroup.subset_closure h1) a.val

private lemma swap_cast_ne_of_sub_zmod10 (a b : ZMod 10)
    (h : b - a = 1 ∨ b - a = 3 ∨ b - a = 7 ∨ b - a = 9) :
    Equiv.swap (2 : ZMod 5) 4 (ZMod.cast a) ≠
      Equiv.swap (2 : ZMod 5) 4 (ZMod.cast b) := by
  revert a b h
  decide

private lemma eq_of_swap_cast_eq_zmod10 (a b₁ b₂ : ZMod 10)
    (h1 : b₁ - a = 1 ∨ b₁ - a = 3 ∨ b₁ - a = 7 ∨ b₁ - a = 9)
    (h2 : b₂ - a = 1 ∨ b₂ - a = 3 ∨ b₂ - a = 7 ∨ b₂ - a = 9)
    (hswap : Equiv.swap (2 : ZMod 5) 4 (ZMod.cast b₁) =
      Equiv.swap (2 : ZMod 5) 4 (ZMod.cast b₂)) :
    b₁ = b₂ := by
  revert a b₁ b₂ h1 h2 hswap
  decide

private lemma exists_lift_neighbor_zmod10 (a : ZMod 10) (y : ZMod 5)
    (hne : Equiv.swap (2 : ZMod 5) 4 (ZMod.cast a) ≠ y) :
    ∃ b : ZMod 10, b ≠ a ∧ (b - a = 1 ∨ b - a = 3 ∨ b - a = 7 ∨ b - a = 9) ∧
      Equiv.swap (2 : ZMod 5) 4 (ZMod.cast b) = y := by
  revert a y hne
  decide

private lemma surj_swap_cast_zmod10 (y : ZMod 5) :
    ∃ a : ZMod 10, Equiv.swap (2 : ZMod 5) 4 (ZMod.cast a) = y := by
  revert y
  decide

private lemma card_fiber_swap_cast_zmod10 (y : ZMod 5) :
    (Finset.univ.filter fun a : ZMod 10 ↦
      Equiv.swap (2 : ZMod 5) 4 (ZMod.cast a) = y).card = 2 := by
  revert y
  decide

private lemma adj_circulant_zmod10_iff (a b : ZMod 10) :
    (circulantGraph ({Multiplicative.ofAdd (1 : ZMod 10), Multiplicative.ofAdd 3,
      Multiplicative.ofAdd 7, Multiplicative.ofAdd 9} : Set (Multiplicative (ZMod 10)))).Adj
      (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      b - a = 1 ∨ b - a = 3 ∨ b - a = 7 ∨ b - a = 9 := by
  rw [circulantGraph_adj]
  have h1 : (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b =
      Multiplicative.ofAdd (b - a) := by
    rw [mul_comm, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
  have h2 : (Multiplicative.ofAdd b)⁻¹ * Multiplicative.ofAdd a =
      Multiplicative.ofAdd (a - b) := by
    rw [mul_comm, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
  rw [h1, h2]
  simp only [Multiplicative.ofAdd.injective.ne_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Multiplicative.ofAdd.injective.eq_iff]
  revert a b
  decide

private lemma adj_circulant_zmod5_iff (x y : ZMod 5) :
    (circulantGraph ({Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd 2,
      Multiplicative.ofAdd 3, Multiplicative.ofAdd 4} : Set (Multiplicative (ZMod 5)))).Adj
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ x ≠ y := by
  rw [circulantGraph_adj]
  have h1 : (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y =
      Multiplicative.ofAdd (y - x) := by
    rw [mul_comm, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
  have h2 : (Multiplicative.ofAdd y)⁻¹ * Multiplicative.ofAdd x =
      Multiplicative.ofAdd (x - y) := by
    rw [mul_comm, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
  rw [h1, h2]
  simp only [Multiplicative.ofAdd.injective.ne_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Multiplicative.ofAdd.injective.eq_iff]
  revert x y
  decide

private lemma mem_zpowers_three_zmod6_iff (x : Multiplicative (ZMod 6)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) ↔
      x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 3 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [Subgroup.mem_zpowers_iff]
  simp only [Multiplicative.ofAdd.injective.eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k : ZMod 6) * 3 = a := by
      have h := congrArg Multiplicative.toAdd hk
      simpa only [← ofAdd_zsmul, toAdd_ofAdd, zsmul_eq_mul] using h
    subst hk'
    have hz : ∀ z : ZMod 6, z * 3 = 0 ∨ z * 3 = 3 := by decide
    exact hz (k : ZMod 6)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

end PrivateHelpers

/-! ### Compiling counterexamples for all four compiled-source discrepancies -/

section ErrataCounterexamples

/-- **Counterexample for Erratum 1**: on `G = H = Multiplicative ℤ` and any nontrivial discrete
uniform alphabet `A`, there exists a map `τ : (G → A) → (H → A)` whose identity evaluation
`x ↦ τ x 1` is not uniformly continuous. -/
theorem counterexample_eval_one_not_uniformContinuous (A : Type*)
    [UniformSpace A] [DiscreteUniformity A] [Nontrivial A] :
    ∃ τ : (Multiplicative ℤ → A) → (Multiplicative ℤ → A),
      ¬ UniformContinuous (fun x : Multiplicative ℤ → A ↦ τ x 1) :=
  Dynamics.exists_not_uniformContinuous_eval_one_witness A

/-- **Counterexample for Erratum 2**: on `G := Multiplicative (ZMod 4)` with symmetric loop-free
generating set `S := {ofAdd 1, ofAdd 2, ofAdd 3}` and normal subgroup
`N := Subgroup.zpowers (ofAdd 2)`, the circulant graph `circulantGraph S` is connected, yet no
simple graph `Γ'` on `G ⧸ N` admits a graph homomorphism `circulantGraph S →g Γ'` extending the
quotient map `QuotientGroup.mk' N`. -/
theorem counterexample_quotient_circulant_not_graphHom :
    let G := Multiplicative (ZMod 4)
    let S : Set G :=
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 3}
    let N : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (circulantGraph S).Connected ∧
      ∀ Γ' : SimpleGraph (G ⧸ N),
        ¬ ∃ ψ : circulantGraph S →g Γ', ∀ g : G, ψ g = QuotientGroup.mk' N g := by
  intro G S N
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hinv : (Multiplicative.ofAdd a)⁻¹ = Multiplicative.ofAdd (-a) :=
      (ofAdd_neg a).symm
    simp only [S, Set.mem_inv, hinv, Set.mem_insert_iff, Set.mem_singleton_iff,
      Multiplicative.ofAdd.injective.eq_iff]
    revert a
    decide
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · rw [circulantGraph_def]
    exact connected_cayleyGraph_of_closure_eq_top
      (closure_eq_top_of_ofAdd_one_mem (by simp [S]))
  · rintro Γ' ⟨ψ, hψ⟩
    have hadj : (circulantGraph S).Adj (1 : G) (Multiplicative.ofAdd 2) := by
      rw [circulantGraph_adj]
      refine ⟨by decide, Or.inl ?_⟩
      simp [S]
    have hrel := ψ.map_rel hadj
    rw [hψ 1, hψ (Multiplicative.ofAdd 2), map_one] at hrel
    have hmem : Multiplicative.ofAdd (2 : ZMod 4) ∈ N := Subgroup.mem_zpowers _
    have hq : QuotientGroup.mk' N (Multiplicative.ofAdd (2 : ZMod 4)) = 1 :=
      MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' N).ge hmem)
    rw [hq] at hrel
    exact Γ'.loopless.irrefl 1 hrel

/-- **Counterexample for Erratum 3a**: on `G := Multiplicative (ZMod 4)` with
`S := {ofAdd 1, ofAdd 3}` ($C_4$), the vertex shift `ψ(h) = h * ofAdd 1` is a graph isomorphism,
covering map, `1`-fold covering, and Angluin–Gardiner graph covering, yet is not a group
homomorphism. -/
theorem counterexample_coveringMap_shift_not_monoidHom :
    let G := Multiplicative (ZMod 4)
    let S : Set G := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 3}
    let ψ : circulantGraph S →g circulantGraph S :=
      { toFun := fun h ↦ h * Multiplicative.ofAdd 1
        map_rel' := by
          intro u v hadj
          rw [circulantGraph_adj] at hadj ⊢
          have hinv : (u * Multiplicative.ofAdd 1)⁻¹ * (v * Multiplicative.ofAdd 1) = u⁻¹ * v := by
            rw [mul_inv, mul_comm v _, ← mul_assoc, inv_mul_cancel_right]
          have hinv2 : (v * Multiplicative.ofAdd 1)⁻¹ * (u * Multiplicative.ofAdd 1) = v⁻¹ * u := by
            rw [mul_inv, mul_comm u _, ← mul_assoc, inv_mul_cancel_right]
          rw [hinv, hinv2]
          exact ⟨fun heq ↦ hadj.1 (mul_right_cancel heq), hadj.2⟩ }
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (circulantGraph S).Connected ∧
      IsGraphIso ψ ∧ IsCoveringMap ψ ∧ IsNFoldCoveringMap 1 ψ ∧ IsGraphCovering ψ ∧
      ¬ ∃ φ : G →* G, ∀ h : G, φ h = ψ h := by
  intro G S ψ
  have hbij : Function.Bijective ψ :=
    (Equiv.mulRight (Multiplicative.ofAdd (1 : ZMod 4))).bijective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hinv : (Multiplicative.ofAdd a)⁻¹ = Multiplicative.ofAdd (-a) :=
      (ofAdd_neg a).symm
    simp only [S, Set.mem_inv, hinv, Set.mem_insert_iff, Set.mem_singleton_iff,
      Multiplicative.ofAdd.injective.eq_iff]
    revert a
    decide
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · rw [circulantGraph_def]
    exact connected_cayleyGraph_of_closure_eq_top
      (closure_eq_top_of_ofAdd_one_mem (by simp [S]))
  · exact (isGraphIso_iff ψ).mpr hbij
  · exact (isCoveringMap_iff ψ).mpr hbij.surjective
  · rw [isNFoldCoveringMap_iff]
    refine ⟨(isCoveringMap_iff ψ).mpr hbij.surjective, fun y ↦ ?_⟩
    let e : {x : G // ψ x = y} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨(Equiv.mulRight (Multiplicative.ofAdd (1 : ZMod 4))).symm y,
          (Equiv.mulRight (Multiplicative.ofAdd (1 : ZMod 4))).apply_symm_apply y⟩
        left_inv := fun x ↦ Subtype.ext
          ((Equiv.mulRight (Multiplicative.ofAdd (1 : ZMod 4))).symm_apply_eq.mpr x.2.symm)
        right_inv := fun _ ↦ rfl }
    exact ⟨(Equiv.finite_iff e).mpr inferInstance,
      by simpa only [Nat.card_unique] using Nat.card_congr e⟩
  · rw [isGraphCovering_iff]
    refine ⟨(isCoveringMap_iff ψ).mpr hbij.surjective, fun v ↦ ?_⟩
    have hadj_iff : ∀ a b : G, (circulantGraph S).Adj (ψ a) (ψ b) ↔
        (circulantGraph S).Adj a b := by
      intro a b
      rw [circulantGraph_adj, circulantGraph_adj]
      have hinv : (ψ a)⁻¹ * ψ b = a⁻¹ * b := by
        change (a * Multiplicative.ofAdd 1)⁻¹ * (b * Multiplicative.ofAdd 1) = a⁻¹ * b
        rw [mul_inv, mul_comm b _, ← mul_assoc, inv_mul_cancel_right]
      have hinv2 : (ψ b)⁻¹ * ψ a = b⁻¹ * a := by
        change (b * Multiplicative.ofAdd 1)⁻¹ * (a * Multiplicative.ofAdd 1) = b⁻¹ * a
        rw [mul_inv, mul_comm a _, ← mul_assoc, inv_mul_cancel_right]
      rw [hinv, hinv2]
      exact and_congr_left' hbij.injective.eq_iff.ne
    refine ⟨fun u₁ u₂ hu ↦ Subtype.ext (hbij.injective (Subtype.ext_iff.mp hu)), fun w ↦ ?_⟩
    let e := Equiv.mulRight (Multiplicative.ofAdd (1 : ZMod 4))
    have hadj : (circulantGraph S).Adj v (e.symm w.1) := by
      rw [← hadj_iff v (e.symm w.1)]
      have hw : (circulantGraph S).Adj (ψ v) w.1 := (SimpleGraph.mem_neighborSet _ _ _).mp w.2
      have he : ψ (e.symm w.1) = w.1 := e.apply_symm_apply w.1
      rwa [he]
    refine ⟨⟨e.symm w.1, hadj⟩, Subtype.ext ?_⟩
    rw [neighborMap_coe]
    exact e.apply_symm_apply w.1
  · rintro ⟨φ, hφ⟩
    have h1 := hφ 1
    rw [map_one] at h1
    change (1 : G) = 1 * Multiplicative.ofAdd 1 at h1
    rw [one_mul] at h1
    exact absurd h1 (by decide)

/-- **Counterexample for Erratum 3b**: even under identity preservation `ψ 1 = 1` and a strict
`2`-fold Angluin–Gardiner covering between finite connected symmetric loop-free circulant graphs
(`C₁₀ → K₅`), a covering map need not be a group homomorphism. -/
theorem counterexample_identityPreserving_angluinCovering_not_monoidHom :
    let H := Multiplicative (ZMod 10)
    let S_H : Set H :=
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd 3,
        Multiplicative.ofAdd 7, Multiplicative.ofAdd 9}
    let G := Multiplicative (ZMod 5)
    let S_G : Set G :=
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
        Multiplicative.ofAdd 3, Multiplicative.ofAdd 4}
    let f : H → G := fun h ↦
      Multiplicative.ofAdd (Equiv.swap (2 : ZMod 5) 4 (ZMod.cast (Multiplicative.toAdd h)))
    let ψ : circulantGraph S_H →g circulantGraph S_G :=
      { toFun := f
        map_rel' := by
          intro u v hadj
          obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective u
          obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective v
          rw [adj_circulant_zmod10_iff] at hadj
          rw [adj_circulant_zmod5_iff]
          exact swap_cast_ne_of_sub_zmod10 a b hadj }
    S_H⁻¹ = S_H ∧ (1 : H) ∉ S_H ∧ S_G⁻¹ = S_G ∧ (1 : G) ∉ S_G ∧
      (circulantGraph S_H).Connected ∧ (circulantGraph S_G).Connected ∧
      ψ 1 = 1 ∧ IsCoveringMap ψ ∧ IsNFoldCoveringMap 2 ψ ∧ IsGraphCovering ψ ∧
      ¬ ∃ φ : H →* G, ∀ h : H, φ h = ψ h := by
  intro H S_H G S_G f ψ
  have hcov : IsCoveringMap ψ := by
    rw [isCoveringMap_iff]
    intro y
    obtain ⟨y₀, rfl⟩ := Multiplicative.ofAdd.surjective y
    obtain ⟨a, ha⟩ := surj_swap_cast_zmod10 y₀
    exact ⟨Multiplicative.ofAdd a, congrArg Multiplicative.ofAdd ha⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hcov, ?_, ?_, ?_⟩
  · ext x
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hinv : (Multiplicative.ofAdd a)⁻¹ = Multiplicative.ofAdd (-a) :=
      (ofAdd_neg a).symm
    simp only [S_H, Set.mem_inv, hinv, Set.mem_insert_iff, Set.mem_singleton_iff,
      Multiplicative.ofAdd.injective.eq_iff]
    revert a
    decide
  · simp only [S_H, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · ext x
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hinv : (Multiplicative.ofAdd a)⁻¹ = Multiplicative.ofAdd (-a) :=
      (ofAdd_neg a).symm
    simp only [S_G, Set.mem_inv, hinv, Set.mem_insert_iff, Set.mem_singleton_iff,
      Multiplicative.ofAdd.injective.eq_iff]
    revert a
    decide
  · simp only [S_G, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · rw [circulantGraph_def]
    exact connected_cayleyGraph_of_closure_eq_top
      (closure_eq_top_of_ofAdd_one_mem (by simp [S_H]))
  · rw [circulantGraph_def]
    exact connected_cayleyGraph_of_closure_eq_top
      (closure_eq_top_of_ofAdd_one_mem (by simp [S_G]))
  · decide
  · rw [isNFoldCoveringMap_iff]
    refine ⟨hcov, fun y ↦ ?_⟩
    obtain ⟨y₀, rfl⟩ := Multiplicative.ofAdd.surjective y
    let e : {x : H // ψ x = Multiplicative.ofAdd y₀} ≃
        {a : ZMod 10 // Equiv.swap (2 : ZMod 5) 4 (ZMod.cast a) = y₀} :=
      { toFun := fun x ↦ ⟨Multiplicative.toAdd x.1,
          Multiplicative.ofAdd.injective x.2⟩
        invFun := fun a ↦ ⟨Multiplicative.ofAdd a.1,
          congrArg Multiplicative.ofAdd a.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    refine ⟨(Equiv.finite_iff e).mpr inferInstance, ?_⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_fiber_swap_cast_zmod10 y₀
  · rw [isGraphCovering_iff]
    refine ⟨hcov, fun v ↦ ⟨?_, ?_⟩⟩
    · intro u₁ u₂ hu
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective v
      obtain ⟨b₁, hb₁⟩ := Multiplicative.ofAdd.surjective u₁.1
      obtain ⟨b₂, hb₂⟩ := Multiplicative.ofAdd.surjective u₂.1
      have hadj₁ := (adj_circulant_zmod10_iff a b₁).mp (hb₁ ▸ u₁.2)
      have hadj₂ := (adj_circulant_zmod10_iff a b₂).mp (hb₂ ▸ u₂.2)
      have hswap : Equiv.swap (2 : ZMod 5) 4 (ZMod.cast b₁) =
          Equiv.swap (2 : ZMod 5) 4 (ZMod.cast b₂) := by
        have hu' : ψ u₁.1 = ψ u₂.1 := Subtype.ext_iff.mp hu
        rw [← hb₁, ← hb₂] at hu'
        exact Multiplicative.ofAdd.injective hu'
      exact Subtype.ext (hb₁ ▸ hb₂ ▸ congrArg Multiplicative.ofAdd
        (eq_of_swap_cast_eq_zmod10 a b₁ b₂ hadj₁ hadj₂ hswap))
    · intro w
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective v
      obtain ⟨y, hy⟩ := Multiplicative.ofAdd.surjective w.1
      have hne : Equiv.swap (2 : ZMod 5) 4 (ZMod.cast a) ≠ y :=
        (adj_circulant_zmod5_iff (Equiv.swap (2 : ZMod 5) 4 (ZMod.cast a)) y).mp (hy ▸ w.2)
      obtain ⟨b, _, hadj_b, hswap_b⟩ := exists_lift_neighbor_zmod10 a y hne
      have hadj_u : (circulantGraph S_H).Adj (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) :=
        (adj_circulant_zmod10_iff a b).mpr hadj_b
      refine ⟨⟨Multiplicative.ofAdd b, hadj_u⟩, Subtype.ext ?_⟩
      rw [← hy]
      exact congrArg Multiplicative.ofAdd hswap_b
  · rintro ⟨φ, hφ⟩
    have h1 : φ (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
      rw [hφ]
      decide
    have h2 : φ (Multiplicative.ofAdd 2) = Multiplicative.ofAdd 2 := by
      have hmul : Multiplicative.ofAdd (2 : ZMod 10) =
          Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 :=
        (ofAdd_add 1 1).symm
      rw [hmul, map_mul, h1, ← ofAdd_add]
      decide
    have h2' : φ (Multiplicative.ofAdd 2) = Multiplicative.ofAdd 4 := by
      rw [hφ]
      decide
    exact absurd (h2.symm.trans h2') (by decide)

/-- **Counterexample for Erratum 4**: on `G := Multiplicative ℤ` and `A := Fin 2` with
`φ := MonoidHom.id G`, the right-neighbor shift `τ x g := x (g * ofAdd 1)` is a `φ`-cellular
automaton, yet the factored pullback `phiPullback ((kerLift φ).comp (mk' φ.ker))` does not equal
`τ`. -/
theorem counterexample_section5_proof_step_pullback_ne :
    let G := Multiplicative ℤ
    let A := Fin 2
    let φ := MonoidHom.id G
    let τ : (G → A) → (G → A) := fun x g ↦ x (g * Multiplicative.ofAdd 1)
    Dynamics.IsPhiCellularAutomaton φ τ ∧
      Dynamics.phiPullback (A := A) ((QuotientGroup.kerLift φ).comp (QuotientGroup.mk' φ.ker)) ≠
        τ := by
  intro G A φ τ
  refine ⟨⟨{Multiplicative.ofAdd 1}, fun p ↦ p ⟨Multiplicative.ofAdd 1, by simp⟩,
    fun x g ↦ ?_⟩, fun hEq ↦ ?_⟩
  · simp [τ, φ, Dynamics.shiftAction_apply]
  · let step : G := Multiplicative.ofAdd 1
    let x₀ : G → A := fun g ↦ if g = step then 1 else 0
    have hx := congrFun (congrFun hEq x₀) 1
    have hfact : (QuotientGroup.kerLift φ).comp (QuotientGroup.mk' φ.ker) = φ :=
      MonoidHom.ext (QuotientGroup.kerLift_mk φ)
    rw [hfact, Dynamics.phiPullback_apply, MonoidHom.id_apply] at hx
    have hne : (1 : G) ≠ step := by decide
    simp only [x₀, τ, one_mul, hne, ↓reduceIte] at hx
    exact absurd hx (by decide)

end ErrataCounterexamples

/-! ### Concrete intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness for Section 8: on `H := Multiplicative (ZMod 6)` ($C_6$) with
`S_H := {ofAdd 1, ofAdd 5}` and `N := Subgroup.zpowers (ofAdd 3)` (`Nat.card N = 2`),
`quotientCirculantHom` is a `2`-fold Angluin–Gardiner covering onto $C_3$, and pullback along
`QuotientGroup.mk' N` yields an injective `(QuotientGroup.mk' N)`-cellular automaton over
`Fin 2`. -/
theorem witness_quotient_circulant_covering_and_injective_phiCA :
    let H := Multiplicative (ZMod 6)
    let S_H : Set H := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 5}
    let N : Subgroup H := Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))
    ∃ hdisj : Disjoint S_H (N : Set H),
      let ψ := quotientCirculantHom N S_H hdisj
      S_H⁻¹ = S_H ∧ (1 : H) ∉ S_H ∧ (circulantGraph S_H).Connected ∧
        Nat.card N = 2 ∧
        IsCoveringMap ψ ∧ IsNFoldCoveringMap 2 ψ ∧ IsGraphCovering ψ ∧
        Dynamics.IsPhiCellularAutomaton (QuotientGroup.mk' N)
          (Dynamics.phiPullback (A := Fin 2) (QuotientGroup.mk' N)) ∧
        Function.Injective (Dynamics.phiPullback (A := Fin 2) (QuotientGroup.mk' N)) := by
  intro H S_H N
  have hinv : S_H⁻¹ = S_H := by
    ext x
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hinv_a : (Multiplicative.ofAdd a)⁻¹ = Multiplicative.ofAdd (-a) :=
      (ofAdd_neg a).symm
    simp only [S_H, Set.mem_inv, hinv_a, Set.mem_insert_iff, Set.mem_singleton_iff,
      Multiplicative.ofAdd.injective.eq_iff]
    revert a
    decide
  have h1 : (1 : H) ∉ S_H := by
    simp only [S_H, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have hconn : (circulantGraph S_H).Connected := by
    rw [circulantGraph_def]
    exact connected_cayleyGraph_of_closure_eq_top
      (closure_eq_top_of_ofAdd_one_mem (by simp [S_H]))
  have hdisj : Disjoint S_H (N : Set H) := by
    rw [Set.disjoint_left]
    intro x hxS hxN
    rw [SetLike.mem_coe, mem_zpowers_three_zmod6_iff] at hxN
    rcases hxS with rfl | rfl <;> rcases hxN with h | h <;> exact absurd h (by decide)
  have hcard : Nat.card N = 2 := by
    let e : N ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = Multiplicative.ofAdd 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then
          ⟨Multiplicative.ofAdd 0, (mem_zpowers_three_zmod6_iff _).mpr (Or.inl rfl)⟩
          else ⟨Multiplicative.ofAdd 3, (mem_zpowers_three_zmod6_iff _).mpr (Or.inr rfl)⟩
        left_inv := fun x ↦ by
          rcases (mem_zpowers_three_zmod6_iff x.1).mp x.2 with h0 | h3
          · apply Subtype.ext
            simp only [h0, ↓reduceIte, ofAdd_zero]
          · apply Subtype.ext
            have hne : x.1 ≠ Multiplicative.ofAdd 0 := by rw [h3]; decide
            simp only [hne, ↓reduceIte]
            exact h3.symm
        right_inv := fun ⟨val, hlt⟩ ↦ by
          match val, hlt with
          | 0, _ => rfl
          | 1, _ => rfl }
    simpa only [Nat.card_fin] using Nat.card_congr e
  have hcoset : ∀ s₁ ∈ S_H, ∀ s₂ ∈ S_H, s₁⁻¹ * s₂ ∈ N → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hmem
    rw [mem_zpowers_three_zmod6_iff] at hmem
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · rfl
    · rcases hmem with h | h <;> exact absurd h (by decide)
    · rcases hmem with h | h <;> exact absurd h (by decide)
    · rfl
  have : Finite N := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  refine ⟨hdisj, hinv, h1, hconn, hcard,
    isCoveringMap_quotientCirculantHom N S_H hdisj,
    hcard ▸ isNFoldCoveringMap_quotientCirculantHom N S_H hdisj,
    isGraphCovering_quotientCirculantHom N S_H hdisj h1 hinv hcoset,
    exists_injective_quotient_phiCA N S_H hdisj⟩

/-- Concrete intended-domain witness for Section 7: on `H := Multiplicative (ZMod 6)` and
`G := Multiplicative (ZMod 3)` with `φ : H →* G` induced by `ZMod.cast`, over `𝕂 = V = ZMod 2`,
the `φ`-linear cellular automaton `τ x h := x (φ h) + x (φ h * ofAdd 1)` satisfies all four
equivalent conditions of `linear_curtis_hedlund`. -/
theorem witness_linear_phiCA_over_finite_cyclic :
    let _ : UniformSpace (ZMod 2) := ⊥
    have _ : DiscreteUniformity (ZMod 2) := ⟨rfl⟩
    let H := Multiplicative (ZMod 6)
    let G := Multiplicative (ZMod 3)
    let φ : H →* G := AddMonoidHom.toMultiplicative
      (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)).toAddMonoidHom
    let τ : (G → ZMod 2) → (H → ZMod 2) :=
      fun x h ↦ x (φ h) + x (φ h * Multiplicative.ofAdd 1)
    Dynamics.IsLinearPhiCellularAutomaton (ZMod 2) φ τ ∧
      UniformContinuous τ ∧ Continuous τ ∧ ContinuousAt τ 0 := by
  intro _ _ H G φ τ
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let step : G := Multiplicative.ofAdd 1
  have hMem : Dynamics.HasPhiMemorySet φ τ ({1, step} : Finset G) := by
    refine ⟨fun p ↦ p ⟨1, by simp⟩ + p ⟨step, by simp⟩, fun x h ↦ ?_⟩
    simp [τ, step, Dynamics.shiftAction_apply]
  have hLin : IsLinearMap (ZMod 2) τ := by
    refine {
      map_add := fun x y ↦ funext fun h ↦ by simp only [τ, Pi.add_apply]; ring
      map_smul := fun k x ↦ funext fun h ↦ by simp only [τ, Pi.smul_apply, smul_eq_mul]; ring
    }
  have hLinCA : Dynamics.IsLinearPhiCellularAutomaton (ZMod 2) φ τ := ⟨⟨_, hMem⟩, hLin⟩
  have hEq : Dynamics.IsPhiEquivariant φ τ := hLinCA.1.isPhiEquivariant
  have htfae := linear_curtis_hedlund (ZMod 2) φ τ hEq hLin
  exact ⟨hLinCA, htfae.out 1 2 |>.mp hLinCA, htfae.out 1 3 |>.mp hLinCA,
    htfae.out 1 4 |>.mp hLinCA⟩

end NonVacuityWitnesses

end Papers.arxiv_2502_19372
