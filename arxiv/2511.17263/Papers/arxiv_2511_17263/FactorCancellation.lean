module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibtsam A. R. Alroily and Brahim Chaourar,
   "A super-multiplicative inequality for the number of finite unlabeled arbitrary and T_0
   topologies", arXiv:2511.17263 (v1), https://arxiv.org/abs/2511.17263v1. Original paper copyright
   (c) 2025 Ibtsam A. R. Alroily and Brahim Chaourar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_17263.WSum

/-!
# Subtopology Homeomorphisms, Counterexamples, and Factor Cancellativity of `wSum`

Homeomorphism preservation across intersection, co-topology, and shift topologies, finite $T_0$
counterexamples clarifying ambient open-set equivalence versus intrinsic subspace homeomorphism,
uniqueness of the left ground set $E_1$ as the sole open set of cardinality $|E_1|$ in
$\tau_1 \oplus_w \tau_2$, and factor cancellativity and congruence of `wSum` up to homeomorphism
for Ibtsam A. R. Alroily and Brahim Chaourar, *A super-multiplicative inequality for the number of
finite unlabeled arbitrary and $T_0$ topologies* (`arXiv:2511.17263v1`).

## Main declarations

* **Subtopology, co-topology, and shift homeomorphisms**:
  - `Papers.arxiv_2511_17263.AreHomeomorphicOpens.interTopology`,
    `Papers.arxiv_2511_17263.IsTopologyHomeomorph.coTopology`,
    `Papers.arxiv_2511_17263.AreHomeomorphicTopologies.coTopology`,
    `Papers.arxiv_2511_17263.AreHomeomorphicOpens.coTopology_sdiff`,
    `Papers.arxiv_2511_17263.AreHomeomorphicOpens.shiftTopology`: preservation of homeomorphisms
    across intersection topologies, co-topologies, and shift topologies.
* **Open-set count invariance and ambient-equivalence counterexamples**:
  - `Papers.arxiv_2511_17263.IsTopologyHomeomorph.ncard_opens_eq`,
    `Papers.arxiv_2511_17263.AreHomeomorphicTopologies.ncard_opens_eq`,
    `Papers.arxiv_2511_17263.exists_subspace_homeomorphic_opens_not_homeomorphic_shiftTopology`,
    `Papers.arxiv_2511_17263.exists_homeomorph_imageSub_ne_of_areHomeomorphicOpens`: open-set
    count invariance and counterexamples clarifying ambient open-set equivalence versus subspace
    homeomorphism.
* **Left-ground cardinality uniqueness, factor cancellativity, and congruence**:
  - `Papers.arxiv_2511_17263.eq_left_ground_of_mem_wSum_ncard`,
    `Papers.arxiv_2511_17263.imageSub_left_ground_of_isTopologyHomeomorph_wSum`,
    `Papers.arxiv_2511_17263.areHomeomorphicOpens_left_ground_of_wSum`: uniqueness of $E_1$ as
    the sole open set of cardinality $|E_1|$ in $\tau_1 \oplus_w \tau_2$, forcing any homeomorphism
    between $w$-sums with equal left-ground cardinalities to map $E_{11}$ onto $E_{12}$.
  - `Papers.arxiv_2511_17263.areHomeomorphicTopologies_factors_of_wSum`,
    `Papers.arxiv_2511_17263.AreHomeomorphicTopologies.wSum`: cancellativity and congruence of
    `wSum` up to homeomorphism.

## Source correspondence

- `Axioms_TmnInequality.tex` (`arXiv:2511.17263v1`), Section 3
  (lines 185–210):
  - `\label{subtopoIsomorphism}` (Lemma 3.1, lines 187–198):
    `Papers.arxiv_2511_17263.AreHomeomorphicOpens.interTopology`,
    `Papers.arxiv_2511_17263.AreHomeomorphicTopologies.coTopology`,
    `Papers.arxiv_2511_17263.AreHomeomorphicOpens.coTopology_sdiff`,
    `Papers.arxiv_2511_17263.AreHomeomorphicOpens.shiftTopology`.
  - Supporting factor-recovery and well-definedness results for `\label{WsumInjective}`
    (Theorem 3.2, lines 200–210):
    `Papers.arxiv_2511_17263.eq_left_ground_of_mem_wSum_ncard`,
    `Papers.arxiv_2511_17263.areHomeomorphicOpens_left_ground_of_wSum`,
    `Papers.arxiv_2511_17263.areHomeomorphicTopologies_factors_of_wSum`,
    `Papers.arxiv_2511_17263.AreHomeomorphicTopologies.wSum`.

## Formalization Notes

- **Ambient open-set equivalence and witnessing homeomorphism in `\label{subtopoIsomorphism}`
  (Lemma 3.1, lines 187–198)**: The hypothesis that $X_1 \in \tau_1$ and $X_2 \in \tau_2$ are
  homeomorphic open sets must be read as ambient open-set equivalence under a homeomorphism of the
  ambient topologies (`Papers.arxiv_2511_17263.AreHomeomorphicOpens`, as defined in
  `\label{TopoIso}`), rather than merely homeomorphism of the subspace topologies
  $\tau_1 \cap X_1$ and $\tau_2 \cap X_2$ even when $\tau_1 = \tau_2$ and $|X_1| = |X_2|$. The
  theorem
  `Papers.arxiv_2511_17263.exists_subspace_homeomorphic_opens_not_homeomorphic_shiftTopology`
  exhibits a finite $T_0$ topology on three points with singleton open sets $X_1 = \{0\}$ and
  $X_2 = \{1\}$ whose shift topologies have four and three open sets respectively and are therefore
  not homeomorphic. Moreover, in line 195 of the proof of `\label{subtopoIsomorphism}`, one must
  restrict a witnessing homeomorphism $\varphi$ satisfying $\varphi(X_1) = X_2$ rather than an
  arbitrary homeomorphism from $\tau_1$ to $\tau_2$
  (`Papers.arxiv_2511_17263.exists_homeomorph_imageSub_ne_of_areHomeomorphicOpens`).
- **Left-ground invariance in `\label{WsumInjective}` (Theorem 3.2, lines 206–209)**: Applying
  `\label{subtopoIsomorphism}` to deduce $\tau_{n1} \cong \tau_{n2}$ and $\tau_{m1} \cong \tau_{m2}$
  from $\tau_{n1} \oplus_w \tau_{m1} \cong \tau_{n2} \oplus_w \tau_{m2}$ when
  $|E_{n1}| = |F_{n1}| = n$ relies on knowing that $E_{n1}$ and $F_{n1}$ are homeomorphic open sets
  in the respective $w$-sums. This holds because $E_1$ is the unique open set of cardinality
  $|E_1|$ in $\tau_1 \oplus_w \tau_2$
  (`Papers.arxiv_2511_17263.eq_left_ground_of_mem_wSum_ncard`),
  so every homeomorphism between the two $w$-sums maps $E_{n1}$ onto $F_{n1}$
  (`Papers.arxiv_2511_17263.imageSub_left_ground_of_isTopologyHomeomorph_wSum`,
  `Papers.arxiv_2511_17263.areHomeomorphicOpens_left_ground_of_wSum`).
-/

public section

namespace Papers.arxiv_2511_17263

/-! ### 1. Preservation of homeomorphisms under intersection, co-topology, and shift operations -/

section SubtopologyHomeomorph

variable {α β : Type*}

/-- If `X₁ ∈ τ₁` and `X₂ ∈ τ₂` are homeomorphic open sets of finite topologies `(E₁, τ₁)` and
`(E₂, τ₂)`, then the intersection topologies `(X₁, interTopology τ₁ X₁)` and
`(X₂, interTopology τ₂ X₂)` are homeomorphic. -/
theorem AreHomeomorphicOpens.interTopology {E₁ : Set α} {τ₁ : Set (Set α)} {X₁ : Set α}
    {E₂ : Set β} {τ₂ : Set (Set β)} {X₂ : Set β}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (hX : AreHomeomorphicOpens E₁ τ₁ X₁ E₂ τ₂ X₂) :
    AreHomeomorphicTopologies X₁ (Papers.arxiv_2511_17263.interTopology τ₁ X₁)
      X₂ (Papers.arxiv_2511_17263.interTopology τ₂ X₂) := by
  rcases areHomeomorphicOpens_iff.mp hX with ⟨hX₁, hX₂, φ, hφ, hφX⟩
  have hX₁E : X₁ ⊆ E₁ := hτ₁.subset_ground hX₁
  let ψ : ↥X₁ → ↥X₂ := fun x ↦
    ⟨(φ ⟨x.1, hX₁E x.2⟩ : β), hφX ▸ mem_imageSub_iff.mpr ⟨⟨x.1, hX₁E x.2⟩, x.2, rfl⟩⟩
  refine areHomeomorphicTopologies_iff.mpr ⟨ψ, isTopologyHomeomorph_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro x x' hxx'
    have hval : (φ ⟨x.1, hX₁E x.2⟩ : β) = (φ ⟨x'.1, hX₁E x'.2⟩ : β) :=
      congrArg (fun z : ↥X₂ ↦ z.1) hxx'
    have hxeq : (⟨x.1, hX₁E x.2⟩ : ↥E₁) = ⟨x'.1, hX₁E x'.2⟩ :=
      hφ.bijective.1 (Subtype.ext hval)
    exact Subtype.ext (congrArg (fun z : ↥E₁ ↦ z.1) hxeq)
  · intro y
    have hy : (y : β) ∈ imageSub φ X₁ := hφX ▸ y.2
    obtain ⟨x, hxX₁, hφx⟩ := mem_imageSub_iff.mp hy
    exact ⟨⟨x.1, hxX₁⟩, Subtype.ext hφx⟩
  · intro U hU
    have himg : imageSub ψ U = imageSub φ U := by
      ext b
      simp only [mem_imageSub_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨⟨x.1, hX₁E x.2⟩, hxU, rfl⟩
      · rintro ⟨z, hzU, rfl⟩
        exact ⟨⟨z.1, hU hzU⟩, hzU, rfl⟩
    rw [himg, mem_interTopology_iff_of_mem hτ₂ hX₂, mem_interTopology_iff_of_mem hτ₁ hX₁,
      hφ.imageSub_mem_iff (hU.trans hX₁E)]
    exact ⟨fun ⟨hUτ, _⟩ ↦ ⟨hUτ, hU⟩,
      fun ⟨hUτ, _⟩ ↦ ⟨hUτ, hφX ▸ imageSub_mono φ hU⟩⟩

/-- Any homeomorphism `φ` between finite ground-set topologies `(E₁, τ₁)` and `(E₂, τ₂)` is also a
homeomorphism between their co-topologies `(E₁, coTopology E₁ τ₁)` and `(E₂, coTopology E₂ τ₂)`. -/
theorem IsTopologyHomeomorph.coTopology {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (hφ : IsTopologyHomeomorph τ₁ τ₂ φ) :
    IsTopologyHomeomorph (Papers.arxiv_2511_17263.coTopology E₁ τ₁)
      (Papers.arxiv_2511_17263.coTopology E₂ τ₂) φ := by
  refine isTopologyHomeomorph_iff.mpr ⟨hφ.bijective, fun X hX ↦ ?_⟩
  rw [mem_coTopology_iff_of_subset (imageSub_subset_ground φ X)
        (fun _ hO ↦ hτ₂.subset_ground hO),
      ← hφ.imageSub_sdiff_ground X,
      hφ.imageSub_mem_iff Set.sdiff_subset,
      ← mem_coTopology_iff_of_subset hX (fun _ hO ↦ hτ₁.subset_ground hO)]

/-- If two finite ground-set topologies `(E₁, τ₁)` and `(E₂, τ₂)` are homeomorphic, then their
co-topologies `(E₁, coTopology E₁ τ₁)` and `(E₂, coTopology E₂ τ₂)` are homeomorphic. -/
theorem AreHomeomorphicTopologies.coTopology {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (h : AreHomeomorphicTopologies E₁ τ₁ E₂ τ₂) :
    AreHomeomorphicTopologies E₁ (Papers.arxiv_2511_17263.coTopology E₁ τ₁)
      E₂ (Papers.arxiv_2511_17263.coTopology E₂ τ₂) := by
  rcases areHomeomorphicTopologies_iff.mp h with ⟨φ, hφ⟩
  exact areHomeomorphicTopologies_iff.mpr ⟨φ, hφ.coTopology hτ₁ hτ₂⟩

/-- If `X₁ ∈ τ₁` and `X₂ ∈ τ₂` are homeomorphic open sets of finite topologies `(E₁, τ₁)` and
`(E₂, τ₂)`, then `E₁ \ X₁` and `E₂ \ X₂` are homeomorphic open sets of the co-topologies
`(E₁, coTopology E₁ τ₁)` and `(E₂, coTopology E₂ τ₂)`. -/
theorem AreHomeomorphicOpens.coTopology_sdiff {E₁ : Set α} {τ₁ : Set (Set α)} {X₁ : Set α}
    {E₂ : Set β} {τ₂ : Set (Set β)} {X₂ : Set β}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (hX : AreHomeomorphicOpens E₁ τ₁ X₁ E₂ τ₂ X₂) :
    AreHomeomorphicOpens E₁ (Papers.arxiv_2511_17263.coTopology E₁ τ₁) (E₁ \ X₁)
      E₂ (Papers.arxiv_2511_17263.coTopology E₂ τ₂) (E₂ \ X₂) := by
  rcases areHomeomorphicOpens_iff.mp hX with ⟨hX₁, hX₂, φ, hφ, rfl⟩
  exact areHomeomorphicOpens_iff.mpr
    ⟨mem_coTopology_iff.mpr ⟨X₁, hX₁, rfl⟩,
     mem_coTopology_iff.mpr ⟨imageSub φ X₁, hX₂, rfl⟩,
     φ, hφ.coTopology hτ₁ hτ₂, hφ.imageSub_sdiff_ground X₁⟩

/-- If `X₁ ∈ τ₁` and `X₂ ∈ τ₂` are homeomorphic open sets of finite topologies `(E₁, τ₁)` and
`(E₂, τ₂)`, then the shift topologies `(E₁ \ X₁, shiftTopology τ₁ X₁)` and
`(E₂ \ X₂, shiftTopology τ₂ X₂)` are homeomorphic. -/
theorem AreHomeomorphicOpens.shiftTopology {E₁ : Set α} {τ₁ : Set (Set α)} {X₁ : Set α}
    {E₂ : Set β} {τ₂ : Set (Set β)} {X₂ : Set β}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (hX : AreHomeomorphicOpens E₁ τ₁ X₁ E₂ τ₂ X₂) :
    AreHomeomorphicTopologies (E₁ \ X₁) (Papers.arxiv_2511_17263.shiftTopology τ₁ X₁)
      (E₂ \ X₂) (Papers.arxiv_2511_17263.shiftTopology τ₂ X₂) := by
  have hX' := hX.coTopology_sdiff hτ₁ hτ₂
  have hX₁c : E₁ \ X₁ ∈ coTopology E₁ τ₁ := (areHomeomorphicOpens_iff.mp hX').1
  have hX₂c : E₂ \ X₂ ∈ coTopology E₂ τ₂ := (areHomeomorphicOpens_iff.mp hX').2.1
  rw [shiftTopology_eq_coTopology_interTopology_coTopology hτ₁,
    shiftTopology_eq_coTopology_interTopology_coTopology hτ₂]
  exact (hX'.interTopology hτ₁.coTopology hτ₂.coTopology).coTopology
    (hτ₁.coTopology.interTopology hX₁c) (hτ₂.coTopology.interTopology hX₂c)

end SubtopologyHomeomorph

/-! ### 2. Open-set count invariance and ambient-equivalence counterexamples -/

section Counterexamples

variable {α β : Type*}

/-- Any homeomorphism between finite ground-set topologies `(E₁, τ₁)` and `(E₂, τ₂)` induces a
bijection between their open-set families, preserving `ncard`. -/
theorem IsTopologyHomeomorph.ncard_opens_eq {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (hφ : IsTopologyHomeomorph τ₁ τ₂ φ) :
    τ₁.ncard = τ₂.ncard := by
  have hinj : Set.InjOn (imageSub φ) τ₁ := by
    intro A hA B hB hAB
    have hAE : A ⊆ E₁ := hτ₁.subset_ground hA
    have hBE : B ⊆ E₁ := hτ₁.subset_ground hB
    calc
      A = imageSub hφ.equiv.symm (imageSub φ A) := (hφ.imageSub_symm_imageSub hAE).symm
      _ = imageSub hφ.equiv.symm (imageSub φ B) := by rw [hAB]
      _ = B := hφ.imageSub_symm_imageSub hBE
  have himg : imageSub φ '' τ₁ = τ₂ := by
    ext Y
    simp only [Set.mem_image]
    refine ⟨?_, fun hY ↦ ?_⟩
    · rintro ⟨X, hX, rfl⟩
      exact (hφ.imageSub_mem_iff (hτ₁.subset_ground hX)).mpr hX
    · have hYE : Y ⊆ E₂ := hτ₂.subset_ground hY
      refine ⟨imageSub hφ.equiv.symm Y, ?_, hφ.imageSub_imageSub_symm hYE⟩
      exact (hφ.symm.imageSub_mem_iff hYE).mpr hY
  rw [← himg, hinj.ncard_image]

/-- Homeomorphic finite ground-set topologies have the same number of open sets. -/
theorem AreHomeomorphicTopologies.ncard_opens_eq {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (h : AreHomeomorphicTopologies E₁ τ₁ E₂ τ₂) :
    τ₁.ncard = τ₂.ncard := by
  rcases areHomeomorphicTopologies_iff.mp h with ⟨φ, hφ⟩
  exact hφ.ncard_opens_eq hτ₁ hτ₂

private lemma areHomeomorphicTopologies_singleton {a : α} {b : β}
    {τ₁ : Set (Set α)} {τ₂ : Set (Set β)}
    (hτ₁ : IsFiniteTopologyOn ({a} : Set α) τ₁)
    (hτ₂ : IsFiniteTopologyOn ({b} : Set β) τ₂) :
    AreHomeomorphicTopologies ({a} : Set α) τ₁ ({b} : Set β) τ₂ := by
  let φ : ↥({a} : Set α) → ↥({b} : Set β) := fun _ ↦ ⟨b, Set.mem_singleton b⟩
  refine areHomeomorphicTopologies_iff.mpr ⟨φ, isTopologyHomeomorph_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩ ⟨x', hx'⟩ _
    rw [Set.mem_singleton_iff] at hx hx'
    exact Subtype.ext (hx.trans hx'.symm)
  · rintro ⟨y, hy⟩
    rw [Set.mem_singleton_iff] at hy
    exact ⟨⟨a, Set.mem_singleton a⟩, Subtype.ext hy.symm⟩
  · intro U hU
    by_cases hUemp : U = ∅
    · subst hUemp
      rw [imageSub_empty]
      exact ⟨fun _ ↦ hτ₁.empty_mem, fun _ ↦ hτ₂.empty_mem⟩
    · obtain ⟨x, hxU⟩ := Set.nonempty_iff_ne_empty.mpr hUemp
      have hx : x = a := Set.mem_singleton_iff.mp (hU hxU)
      have hUeq : U = {a} := Set.Subset.antisymm hU (Set.singleton_subset_iff.mpr (hx ▸ hxU))
      subst hUeq
      have himg : imageSub φ ({a} : Set α) = {b} := by
        refine Set.Subset.antisymm (imageSub_subset_ground φ {a}) ?_
        rw [Set.singleton_subset_iff, mem_imageSub_iff]
        exact ⟨⟨a, Set.mem_singleton a⟩, Set.mem_singleton a, rfl⟩
      rw [himg]
      exact ⟨fun _ ↦ hτ₁.ground_mem, fun _ ↦ hτ₂.ground_mem⟩

/-- There exists a $T_0$ topology `τ` on `Fin 3` and two open sets `X₁, X₂ ∈ τ` of equal
cardinality whose subspace topologies `interTopology τ X₁` and `interTopology τ X₂` are
homeomorphic, yet whose shift topologies `shiftTopology τ X₁` and `shiftTopology τ X₂` have
different open-set counts and are therefore not homeomorphic. -/
theorem exists_subspace_homeomorphic_opens_not_homeomorphic_shiftTopology :
    ∃ (τ : Set (Set (Fin 3))) (X₁ X₂ : Set (Fin 3)),
      IsT0TopologyOn Set.univ τ ∧
      X₁ ∈ τ ∧ X₂ ∈ τ ∧
      X₁.ncard = X₂.ncard ∧
      AreHomeomorphicTopologies Set.univ τ Set.univ τ ∧
      AreHomeomorphicTopologies X₁ (interTopology τ X₁) X₂ (interTopology τ X₂) ∧
      ¬ AreHomeomorphicTopologies (Set.univ \ X₁) (shiftTopology τ X₁)
          (Set.univ \ X₂) (shiftTopology τ X₂) := by
  let τ : Set (Set (Fin 3)) := {U | (2 : Fin 3) ∈ U → (0 : Fin 3) ∈ U}
  let X₁ : Set (Fin 3) := {(0 : Fin 3)}
  let X₂ : Set (Fin 3) := {(1 : Fin 3)}
  have hτ_fin : IsFiniteTopologyOn Set.univ τ :=
    isFiniteTopologyOn_iff.mpr ⟨Set.finite_univ, fun _ _ ↦ Set.subset_univ _,
      fun h ↦ False.elim h, fun _ ↦ Set.mem_univ _,
      fun _ _ hA hB h2 ↦ h2.elim (fun h ↦ Or.inl (hA h)) (fun h ↦ Or.inr (hB h)),
      fun _ _ hA hB h2 ↦ ⟨hA h2.1, hB h2.2⟩⟩
  have hX₁ : X₁ ∈ τ := fun h2 ↦ absurd (Set.mem_singleton_iff.mp h2) (by decide)
  have hX₂ : X₂ ∈ τ := fun h2 ↦ absurd (Set.mem_singleton_iff.mp h2) (by decide)
  have hτ_t0 : IsT0TopologyOn Set.univ τ := by
    refine isT0TopologyOn_iff.mpr ⟨hτ_fin, fun x _ y _ hxy ↦ ?_⟩
    by_cases hx0 : x = 0
    · refine ⟨X₁, hX₁, (ncard_pair_inter_eq_one_iff hxy X₁).mpr ?_⟩
      exact Or.inl ⟨Set.mem_singleton_iff.mpr hx0,
        fun hy ↦ hxy (hx0.trans (Set.mem_singleton_iff.mp hy).symm)⟩
    · by_cases hy0 : y = 0
      · refine ⟨X₁, hX₁, (ncard_pair_inter_eq_one_iff hxy X₁).mpr ?_⟩
        exact Or.inr ⟨fun hx ↦ hx0 (Set.mem_singleton_iff.mp hx),
          Set.mem_singleton_iff.mpr hy0⟩
      · refine ⟨X₂, hX₂, (ncard_pair_inter_eq_one_iff hxy X₂).mpr ?_⟩
        have h12 : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
          match x, y with
          | ⟨0, _⟩, _ => exact absurd rfl hx0
          | _, ⟨0, _⟩ => exact absurd rfl hy0
          | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hxy
          | ⟨1, _⟩, ⟨2, _⟩ => exact Or.inl ⟨rfl, rfl⟩
          | ⟨2, _⟩, ⟨1, _⟩ => exact Or.inr ⟨rfl, rfl⟩
          | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hxy
          | ⟨n + 3, hn⟩, _ => omega
          | _, ⟨m + 3, hm⟩ => omega
        rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨Set.mem_singleton 1, by decide⟩
        · exact Or.inr ⟨by decide, Set.mem_singleton 1⟩
  refine ⟨τ, X₁, X₂, hτ_t0, hX₁, hX₂, ?_, AreHomeomorphicTopologies.refl _ _,
    areHomeomorphicTopologies_singleton (hτ_fin.interTopology hX₁) (hτ_fin.interTopology hX₂), ?_⟩
  · rw [Set.ncard_singleton, Set.ncard_singleton]
  · intro hiso
    have hcnt := hiso.ncard_opens_eq (hτ_fin.shiftTopology hX₁) (hτ_fin.shiftTopology hX₂)
    have hsh₁ : shiftTopology τ X₁ = 𝒫 (Set.univ \ X₁) := by
      ext B
      rw [mem_shiftTopology_iff_of_mem hτ_fin hX₁, Set.mem_powerset_iff]
      exact ⟨And.left, fun hB ↦ ⟨hB, fun _ ↦ Set.mem_union_right B (Set.mem_singleton 0)⟩⟩
    have hsh₂_sub : shiftTopology τ X₂ ⊆ 𝒫 (Set.univ \ X₂) := fun B hB ↦
      (mem_shiftTopology_iff_of_mem hτ_fin hX₂).mp hB |>.1
    have h2_pow : ({(2 : Fin 3)} : Set (Fin 3)) ∈ 𝒫 (Set.univ \ X₂) := by
      rw [Set.mem_powerset_iff, Set.singleton_subset_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨Set.mem_univ 2, by decide⟩
    have h2_not : ({(2 : Fin 3)} : Set (Fin 3)) ∉ shiftTopology τ X₂ := by
      rw [mem_shiftTopology_iff_of_mem hτ_fin hX₂]
      rintro ⟨_, hmem⟩
      have h0 : (0 : Fin 3) ∈ ({(2 : Fin 3)} : Set (Fin 3)) ∪ X₂ :=
        hmem (Set.mem_union_left X₂ (Set.mem_singleton 2))
      rcases h0 with h02 | h01
      · exact absurd (Set.mem_singleton_iff.mp h02) (by decide)
      · exact absurd (Set.mem_singleton_iff.mp h01) (by decide)
    have hssub : shiftTopology τ X₂ ⊂ 𝒫 (Set.univ \ X₂) :=
      ⟨hsh₂_sub, fun hsub ↦ h2_not (hsub h2_pow)⟩
    have hsub₁_fin : (Set.univ \ X₁).Finite := Set.finite_univ.subset Set.sdiff_subset
    have hsub₂_fin : (Set.univ \ X₂).Finite := Set.finite_univ.subset Set.sdiff_subset
    have hsub_card : (Set.univ \ X₁).ncard = (Set.univ \ X₂).ncard :=
      Nat.add_right_cancel
        ((Set.ncard_sdiff_singleton_add_one (Set.mem_univ (0 : Fin 3)) Set.finite_univ).trans
          (Set.ncard_sdiff_singleton_add_one (Set.mem_univ (1 : Fin 3)) Set.finite_univ).symm)
    have hpow_eq : (𝒫 (Set.univ \ X₁)).ncard = (𝒫 (Set.univ \ X₂)).ncard := by
      rw [Set.ncard_powerset _ hsub₁_fin, Set.ncard_powerset _ hsub₂_fin, hsub_card]
    have hlt : (shiftTopology τ X₂).ncard < (𝒫 (Set.univ \ X₂)).ncard :=
      Set.ncard_lt_ncard hssub hsub₂_fin.powerset
    rw [hsh₁, hpow_eq] at hcnt
    exact Nat.ne_of_gt hlt hcnt

/-- Even when `AreHomeomorphicOpens Set.univ τ X₁ Set.univ τ X₂` holds for a finite $T_0$ topology
`τ`, an arbitrary homeomorphism `φ` of `τ` need not map `X₁` onto `X₂`; one must use a witnessing
homeomorphism satisfying `imageSub φ X₁ = X₂`. -/
theorem exists_homeomorph_imageSub_ne_of_areHomeomorphicOpens :
    ∃ (τ : Set (Set (Fin 2))) (X₁ X₂ : Set (Fin 2))
      (φ : ↥(Set.univ : Set (Fin 2)) → ↥(Set.univ : Set (Fin 2))),
      IsT0TopologyOn Set.univ τ ∧
      AreHomeomorphicOpens Set.univ τ X₁ Set.univ τ X₂ ∧
      IsTopologyHomeomorph τ τ φ ∧
      imageSub φ X₁ ≠ X₂ := by
  let τ : Set (Set (Fin 2)) := Set.univ
  let X : Set (Fin 2) := {(0 : Fin 2)}
  let φ : ↥(Set.univ : Set (Fin 2)) → ↥(Set.univ : Set (Fin 2)) :=
    fun x ↦ ⟨1 - x.1, Set.mem_univ _⟩
  have hτ_fin : IsFiniteTopologyOn Set.univ τ :=
    isFiniteTopologyOn_iff.mpr ⟨Set.finite_univ, fun _ _ ↦ Set.subset_univ _,
      Set.mem_univ _, Set.mem_univ _,
      fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩
  have hτ_t0 : IsT0TopologyOn Set.univ τ := by
    refine isT0TopologyOn_iff.mpr ⟨hτ_fin, fun x _ y _ hxy ↦ ?_⟩
    refine ⟨{x}, Set.mem_univ _, (ncard_pair_inter_eq_one_iff hxy {x}).mpr ?_⟩
    exact Or.inl ⟨Set.mem_singleton x, fun hy ↦ hxy (Set.mem_singleton_iff.mp hy).symm⟩
  have hinv : Function.Involutive φ := by
    rintro ⟨x, _⟩
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨n + 2, hn⟩ => omega
  have hφ : IsTopologyHomeomorph τ τ φ :=
    isTopologyHomeomorph_iff.mpr ⟨hinv.bijective,
      fun _ _ ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩⟩
  refine ⟨τ, X, X, φ, hτ_t0, AreHomeomorphicOpens.refl hτ_fin (Set.mem_univ X), hφ, ?_⟩
  intro hEq
  have h1 : (1 : Fin 2) ∈ imageSub φ X :=
    mem_imageSub_iff.mpr ⟨⟨0, Set.mem_univ 0⟩, Set.mem_singleton 0, rfl⟩
  rw [hEq, Set.mem_singleton_iff] at h1
  exact absurd h1 (by decide)

end Counterexamples

/-! ### 3. Cardinality uniqueness of `E₁`, factor cancellativity, and congruence -/

section CancellativityAndCongruence

variable {α β : Type*}

/-- For finite topologies `τ₁` on `E₁` and `τ₂` on `E₂` with disjoint ground sets `E₁` and `E₂`,
the left ground set `E₁` is the unique open set in `wSum E₁ τ₁ τ₂` of cardinality `E₁.ncard`. -/
theorem eq_left_ground_of_mem_wSum_ncard {E₁ E₂ U : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂) (hd : Disjoint E₁ E₂)
    (hU : U ∈ wSum E₁ τ₁ τ₂) (hcard : U.ncard = E₁.ncard) :
    U = E₁ := by
  rw [mem_wSum_iff] at hU
  rcases hU with hU₁ | hU₂
  · exact Set.eq_of_subset_of_ncard_le (hτ₁.subset_ground hU₁) hcard.ge hτ₁.finite_ground
  · rcases mem_invShiftTopology_iff.mp hU₂ with ⟨O₂, hO₂, rfl⟩
    have hdO : Disjoint O₂ E₁ := hd.symm.mono_left (hτ₂.subset_ground hO₂)
    have hO₂_fin : O₂.Finite := hτ₂.finite_of_mem hO₂
    have hsum : O₂.ncard + E₁.ncard = E₁.ncard := by
      rw [← Set.ncard_union_eq hdO hO₂_fin hτ₁.finite_ground, hcard]
    have hO₂_zero : O₂.ncard = 0 := Nat.add_right_cancel (hsum.trans (Nat.zero_add E₁.ncard).symm)
    rw [(Set.ncard_eq_zero hO₂_fin).mp hO₂_zero, Set.empty_union]

/-- Every homeomorphism `φ` from `(E₁₁ ∪ E₂₁, wSum E₁₁ τ₁₁ τ₂₁)` to
`(E₁₂ ∪ E₂₂, wSum E₁₂ τ₁₂ τ₂₂)` maps `E₁₁` onto `E₁₂` whenever `E₁₁.ncard = E₁₂.ncard` and the
target summands are finite topologies on disjoint ground sets `E₁₂` and `E₂₂`. -/
theorem imageSub_left_ground_of_isTopologyHomeomorph_wSum
    {E₁₁ E₂₁ : Set α} {τ₁₁ τ₂₁ : Set (Set α)}
    {E₁₂ E₂₂ : Set β} {τ₁₂ τ₂₂ : Set (Set β)}
    {φ : ↥(E₁₁ ∪ E₂₁) → ↥(E₁₂ ∪ E₂₂)}
    (hτ₁₁ : IsFiniteTopologyOn E₁₁ τ₁₁)
    (hτ₁₂ : IsFiniteTopologyOn E₁₂ τ₁₂) (hτ₂₂ : IsFiniteTopologyOn E₂₂ τ₂₂)
    (hd₂ : Disjoint E₁₂ E₂₂) (hcard : E₁₁.ncard = E₁₂.ncard)
    (hφ : IsTopologyHomeomorph (wSum E₁₁ τ₁₁ τ₂₁) (wSum E₁₂ τ₁₂ τ₂₂) φ) :
    imageSub φ E₁₁ = E₁₂ := by
  have hmem : imageSub φ E₁₁ ∈ wSum E₁₂ τ₁₂ τ₂₂ :=
    (hφ.imageSub_mem_iff Set.subset_union_left).mpr (left_ground_mem_wSum hτ₁₁)
  have hncard : (imageSub φ E₁₁).ncard = E₁₂.ncard :=
    (hφ.ncard_imageSub_eq Set.subset_union_left).trans hcard
  exact eq_left_ground_of_mem_wSum_ncard hτ₁₂ hτ₂₂ hd₂ hmem hncard

/-- If two $w$-sums `(E₁₁ ∪ E₂₁, wSum E₁₁ τ₁₁ τ₂₁)` and `(E₁₂ ∪ E₂₂, wSum E₁₂ τ₁₂ τ₂₂)` are
homeomorphic and `E₁₁.ncard = E₁₂.ncard`, then `E₁₁` and `E₁₂` are homeomorphic open sets of the
two $w$-sums. -/
theorem areHomeomorphicOpens_left_ground_of_wSum
    {E₁₁ E₂₁ : Set α} {τ₁₁ τ₂₁ : Set (Set α)}
    {E₁₂ E₂₂ : Set β} {τ₁₂ τ₂₂ : Set (Set β)}
    (hτ₁₁ : IsFiniteTopologyOn E₁₁ τ₁₁)
    (hτ₁₂ : IsFiniteTopologyOn E₁₂ τ₁₂) (hτ₂₂ : IsFiniteTopologyOn E₂₂ τ₂₂)
    (hd₂ : Disjoint E₁₂ E₂₂) (hcard : E₁₁.ncard = E₁₂.ncard)
    (hiso : AreHomeomorphicTopologies (E₁₁ ∪ E₂₁) (wSum E₁₁ τ₁₁ τ₂₁)
      (E₁₂ ∪ E₂₂) (wSum E₁₂ τ₁₂ τ₂₂)) :
    AreHomeomorphicOpens (E₁₁ ∪ E₂₁) (wSum E₁₁ τ₁₁ τ₂₁) E₁₁
      (E₁₂ ∪ E₂₂) (wSum E₁₂ τ₁₂ τ₂₂) E₁₂ := by
  rcases areHomeomorphicTopologies_iff.mp hiso with ⟨φ, hφ⟩
  exact areHomeomorphicOpens_iff.mpr
    ⟨left_ground_mem_wSum hτ₁₁, left_ground_mem_wSum hτ₁₂, φ, hφ,
     imageSub_left_ground_of_isTopologyHomeomorph_wSum hτ₁₁ hτ₁₂ hτ₂₂ hd₂ hcard hφ⟩

/-- Factor cancellativity of `wSum` up to homeomorphism: if two $w$-sums of disjoint finite
topologies with `E₁₁.ncard = E₁₂.ncard` are homeomorphic, then both their left summands and their
right summands are homeomorphic. -/
theorem areHomeomorphicTopologies_factors_of_wSum
    {E₁₁ E₂₁ : Set α} {τ₁₁ τ₂₁ : Set (Set α)}
    {E₁₂ E₂₂ : Set β} {τ₁₂ τ₂₂ : Set (Set β)}
    (hτ₁₁ : IsFiniteTopologyOn E₁₁ τ₁₁) (hτ₂₁ : IsFiniteTopologyOn E₂₁ τ₂₁)
    (hd₁ : Disjoint E₁₁ E₂₁)
    (hτ₁₂ : IsFiniteTopologyOn E₁₂ τ₁₂) (hτ₂₂ : IsFiniteTopologyOn E₂₂ τ₂₂)
    (hd₂ : Disjoint E₁₂ E₂₂)
    (hcard : E₁₁.ncard = E₁₂.ncard)
    (hiso : AreHomeomorphicTopologies (E₁₁ ∪ E₂₁) (wSum E₁₁ τ₁₁ τ₂₁)
      (E₁₂ ∪ E₂₂) (wSum E₁₂ τ₁₂ τ₂₂)) :
    AreHomeomorphicTopologies E₁₁ τ₁₁ E₁₂ τ₁₂ ∧
      AreHomeomorphicTopologies E₂₁ τ₂₁ E₂₂ τ₂₂ := by
  have hOpen := areHomeomorphicOpens_left_ground_of_wSum hτ₁₁ hτ₁₂ hτ₂₂ hd₂ hcard hiso
  have hW₁ : IsFiniteTopologyOn (E₁₁ ∪ E₂₁) (wSum E₁₁ τ₁₁ τ₂₁) := hτ₁₁.wSum hτ₂₁
  have hW₂ : IsFiniteTopologyOn (E₁₂ ∪ E₂₂) (wSum E₁₂ τ₁₂ τ₂₂) := hτ₁₂.wSum hτ₂₂
  have hleft := hOpen.interTopology hW₁ hW₂
  rw [interTopology_wSum_eq_left hτ₁₁, interTopology_wSum_eq_left hτ₁₂] at hleft
  have hright := hOpen.shiftTopology hW₁ hW₂
  rw [Set.union_sdiff_left, sdiff_eq_left.mpr hd₁.symm,
    Set.union_sdiff_left, sdiff_eq_left.mpr hd₂.symm,
    shiftTopology_wSum_eq_right hτ₁₁ hτ₂₁ hd₁,
    shiftTopology_wSum_eq_right hτ₁₂ hτ₂₂ hd₂] at hright
  exact ⟨hleft, hright⟩

private noncomputable def unionCongrFun {E₁₁ E₂₁ : Set α} {E₁₂ E₂₂ : Set β}
    (e₁ : ↥E₁₁ → ↥E₁₂) (e₂ : ↥E₂₁ → ↥E₂₂) (x : ↥(E₁₁ ∪ E₂₁)) : ↥(E₁₂ ∪ E₂₂) :=
  @dite _ ((x : α) ∈ E₁₁) (Classical.propDecidable _)
    (fun hx ↦ ⟨(e₁ ⟨x.1, hx⟩ : β), Or.inl (e₁ ⟨x.1, hx⟩).2⟩)
    (fun hx ↦ ⟨(e₂ ⟨x.1, x.2.resolve_left hx⟩ : β), Or.inr (e₂ ⟨x.1, x.2.resolve_left hx⟩).2⟩)

private lemma unionCongrFun_coe_left {E₁₁ E₂₁ : Set α} {E₁₂ E₂₂ : Set β}
    (e₁ : ↥E₁₁ → ↥E₁₂) (e₂ : ↥E₂₁ → ↥E₂₂)
    {x : ↥(E₁₁ ∪ E₂₁)} (hx : (x : α) ∈ E₁₁) :
    (unionCongrFun e₁ e₂ x : β) = (e₁ ⟨x.1, hx⟩ : β) := by
  simp only [unionCongrFun, hx, ↓reduceDIte]

private lemma unionCongrFun_coe_right {E₁₁ E₂₁ : Set α} {E₁₂ E₂₂ : Set β}
    (hd₁ : Disjoint E₁₁ E₂₁) (e₁ : ↥E₁₁ → ↥E₁₂) (e₂ : ↥E₂₁ → ↥E₂₂)
    {x : ↥(E₁₁ ∪ E₂₁)} (hx : (x : α) ∈ E₂₁) :
    (unionCongrFun e₁ e₂ x : β) = (e₂ ⟨x.1, hx⟩ : β) := by
  have hxnot : (x : α) ∉ E₁₁ := Set.disjoint_right.mp hd₁ hx
  simp only [unionCongrFun, hxnot, ↓reduceDIte]

private lemma unionCongrFun_left_inv {E₁₁ E₂₁ : Set α} {E₁₂ E₂₂ : Set β}
    (hd₁ : Disjoint E₁₁ E₂₁) (hd₂ : Disjoint E₁₂ E₂₂)
    (e₁ : ↥E₁₁ ≃ ↥E₁₂) (e₂ : ↥E₂₁ ≃ ↥E₂₂) (x : ↥(E₁₁ ∪ E₂₁)) :
    unionCongrFun e₁.symm e₂.symm (unionCongrFun e₁ e₂ x) = x := by
  apply Subtype.ext
  rcases x.2 with hx₁ | hx₂
  · have hy : (unionCongrFun e₁ e₂ x : β) ∈ E₁₂ := by
      rw [unionCongrFun_coe_left e₁ e₂ hx₁]
      exact (e₁ ⟨x.1, hx₁⟩).2
    rw [unionCongrFun_coe_left e₁.symm e₂.symm hy]
    have harg : (⟨(unionCongrFun e₁ e₂ x : β), hy⟩ : ↥E₁₂) = e₁ ⟨x.1, hx₁⟩ :=
      Subtype.ext (unionCongrFun_coe_left e₁ e₂ hx₁)
    rw [harg, e₁.symm_apply_apply]
  · have hy : (unionCongrFun e₁ e₂ x : β) ∈ E₂₂ := by
      rw [unionCongrFun_coe_right hd₁ e₁ e₂ hx₂]
      exact (e₂ ⟨x.1, hx₂⟩).2
    rw [unionCongrFun_coe_right hd₂ e₁.symm e₂.symm hy]
    have harg : (⟨(unionCongrFun e₁ e₂ x : β), hy⟩ : ↥E₂₂) = e₂ ⟨x.1, hx₂⟩ :=
      Subtype.ext (unionCongrFun_coe_right hd₁ e₁ e₂ hx₂)
    rw [harg, e₂.symm_apply_apply]

private noncomputable def unionCongrEquiv {E₁₁ E₂₁ : Set α} {E₁₂ E₂₂ : Set β}
    (hd₁ : Disjoint E₁₁ E₂₁) (hd₂ : Disjoint E₁₂ E₂₂)
    (e₁ : ↥E₁₁ ≃ ↥E₁₂) (e₂ : ↥E₂₁ ≃ ↥E₂₂) :
    ↥(E₁₁ ∪ E₂₁) ≃ ↥(E₁₂ ∪ E₂₂) where
  toFun := unionCongrFun e₁ e₂
  invFun := unionCongrFun e₁.symm e₂.symm
  left_inv := unionCongrFun_left_inv hd₁ hd₂ e₁ e₂
  right_inv := unionCongrFun_left_inv hd₂ hd₁ e₁.symm e₂.symm

private lemma unionCongrEquiv_symm {E₁₁ E₂₁ : Set α} {E₁₂ E₂₂ : Set β}
    (hd₁ : Disjoint E₁₁ E₂₁) (hd₂ : Disjoint E₁₂ E₂₂)
    (e₁ : ↥E₁₁ ≃ ↥E₁₂) (e₂ : ↥E₂₁ ≃ ↥E₂₂) :
    (unionCongrEquiv hd₁ hd₂ e₁ e₂).symm = unionCongrEquiv hd₂ hd₁ e₁.symm e₂.symm := rfl

private lemma imageSub_unionCongrEquiv_of_subset_left {E₁₁ E₂₁ A : Set α} {E₁₂ E₂₂ : Set β}
    (hd₁ : Disjoint E₁₁ E₂₁) (hd₂ : Disjoint E₁₂ E₂₂)
    (e₁ : ↥E₁₁ ≃ ↥E₁₂) (e₂ : ↥E₂₁ ≃ ↥E₂₂) (hA : A ⊆ E₁₁) :
    imageSub (unionCongrEquiv hd₁ hd₂ e₁ e₂) A = imageSub e₁ A := by
  ext y
  simp only [mem_imageSub_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxA, rfl⟩
    exact ⟨⟨x.1, hA hxA⟩, hxA, (unionCongrFun_coe_left e₁ e₂ (hA hxA)).symm⟩
  · rintro ⟨z, hzA, rfl⟩
    exact ⟨⟨z.1, Or.inl z.2⟩, hzA, unionCongrFun_coe_left e₁ e₂ z.2⟩

private lemma imageSub_unionCongrEquiv_of_subset_right {E₁₁ E₂₁ B : Set α} {E₁₂ E₂₂ : Set β}
    (hd₁ : Disjoint E₁₁ E₂₁) (hd₂ : Disjoint E₁₂ E₂₂)
    (e₁ : ↥E₁₁ ≃ ↥E₁₂) (e₂ : ↥E₂₁ ≃ ↥E₂₂) (hB : B ⊆ E₂₁) :
    imageSub (unionCongrEquiv hd₁ hd₂ e₁ e₂) B = imageSub e₂ B := by
  ext y
  simp only [mem_imageSub_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxB, rfl⟩
    exact ⟨⟨x.1, hB hxB⟩, hxB, (unionCongrFun_coe_right hd₁ e₁ e₂ (hB hxB)).symm⟩
  · rintro ⟨z, hzB, rfl⟩
    exact ⟨⟨z.1, Or.inr z.2⟩, hzB, unionCongrFun_coe_right hd₁ e₁ e₂ z.2⟩

private lemma imageSub_unionCongrEquiv_mem_wSum
    {E₁₁ E₂₁ : Set α} {τ₁₁ τ₂₁ : Set (Set α)}
    {E₁₂ E₂₂ : Set β} {τ₁₂ τ₂₂ : Set (Set β)}
    {φ₁ : ↥E₁₁ → ↥E₁₂} {φ₂ : ↥E₂₁ → ↥E₂₂}
    (hτ₁₁ : IsFiniteTopologyOn E₁₁ τ₁₁) (hτ₂₁ : IsFiniteTopologyOn E₂₁ τ₂₁)
    (hd₁ : Disjoint E₁₁ E₂₁) (hd₂ : Disjoint E₁₂ E₂₂)
    (hφ₁ : IsTopologyHomeomorph τ₁₁ τ₁₂ φ₁) (hφ₂ : IsTopologyHomeomorph τ₂₁ τ₂₂ φ₂)
    {X : Set α} (hX : X ∈ wSum E₁₁ τ₁₁ τ₂₁) :
    imageSub (unionCongrEquiv hd₁ hd₂ hφ₁.equiv hφ₂.equiv) X ∈ wSum E₁₂ τ₁₂ τ₂₂ := by
  rw [mem_wSum_iff] at hX
  rcases hX with hX₁ | hX₂
  · have hXE : X ⊆ E₁₁ := hτ₁₁.subset_ground hX₁
    rw [imageSub_unionCongrEquiv_of_subset_left hd₁ hd₂ hφ₁.equiv hφ₂.equiv hXE]
    have heq : (hφ₁.equiv : ↥E₁₁ → ↥E₁₂) = φ₁ := funext fun x ↦ hφ₁.equiv_apply x
    rw [heq]
    exact subset_wSum_left ((hφ₁.imageSub_mem_iff hXE).mpr hX₁)
  · rcases mem_invShiftTopology_iff.mp hX₂ with ⟨O₂, hO₂, rfl⟩
    have hO₂E : O₂ ⊆ E₂₁ := hτ₂₁.subset_ground hO₂
    rw [imageSub_union,
      imageSub_unionCongrEquiv_of_subset_right hd₁ hd₂ hφ₁.equiv hφ₂.equiv hO₂E,
      imageSub_unionCongrEquiv_of_subset_left hd₁ hd₂ hφ₁.equiv hφ₂.equiv Set.Subset.rfl]
    have heq₁ : (hφ₁.equiv : ↥E₁₁ → ↥E₁₂) = φ₁ := funext fun x ↦ hφ₁.equiv_apply x
    have heq₂ : (hφ₂.equiv : ↥E₂₁ → ↥E₂₂) = φ₂ := funext fun x ↦ hφ₂.equiv_apply x
    rw [heq₁, heq₂]
    have hground : imageSub φ₁ E₁₁ = E₁₂ := by
      refine Set.Subset.antisymm (imageSub_subset_ground φ₁ E₁₁) fun y hy ↦ ?_
      obtain ⟨x, hx⟩ := hφ₁.bijective.2 ⟨y, hy⟩
      exact mem_imageSub_iff.mpr ⟨x, x.2, congrArg Subtype.val hx⟩
    rw [hground]
    exact invShiftTopology_subset_wSum
      (mem_invShiftTopology_iff.mpr ⟨imageSub φ₂ O₂, (hφ₂.imageSub_mem_iff hO₂E).mpr hO₂, rfl⟩)

/-- Congruence of `wSum` under homeomorphisms: if `(E₁₁, τ₁₁)` is homeomorphic to `(E₁₂, τ₁₂)` and
`(E₂₁, τ₂₁)` is homeomorphic to `(E₂₂, τ₂₂)` for disjoint finite ground-set topologies, then
`(E₁₁ ∪ E₂₁, wSum E₁₁ τ₁₁ τ₂₁)` is homeomorphic to `(E₁₂ ∪ E₂₂, wSum E₁₂ τ₁₂ τ₂₂)`. -/
theorem AreHomeomorphicTopologies.wSum
    {E₁₁ E₂₁ : Set α} {τ₁₁ τ₂₁ : Set (Set α)}
    {E₁₂ E₂₂ : Set β} {τ₁₂ τ₂₂ : Set (Set β)}
    (hτ₁₁ : IsFiniteTopologyOn E₁₁ τ₁₁) (hτ₂₁ : IsFiniteTopologyOn E₂₁ τ₂₁)
    (hd₁ : Disjoint E₁₁ E₂₁)
    (hτ₁₂ : IsFiniteTopologyOn E₁₂ τ₁₂) (hτ₂₂ : IsFiniteTopologyOn E₂₂ τ₂₂)
    (hd₂ : Disjoint E₁₂ E₂₂)
    (h₁ : AreHomeomorphicTopologies E₁₁ τ₁₁ E₁₂ τ₁₂)
    (h₂ : AreHomeomorphicTopologies E₂₁ τ₂₁ E₂₂ τ₂₂) :
    AreHomeomorphicTopologies (E₁₁ ∪ E₂₁) (Papers.arxiv_2511_17263.wSum E₁₁ τ₁₁ τ₂₁)
      (E₁₂ ∪ E₂₂) (Papers.arxiv_2511_17263.wSum E₁₂ τ₁₂ τ₂₂) := by
  rcases areHomeomorphicTopologies_iff.mp h₁ with ⟨φ₁, hφ₁⟩
  rcases areHomeomorphicTopologies_iff.mp h₂ with ⟨φ₂, hφ₂⟩
  let e := unionCongrEquiv hd₁ hd₂ hφ₁.equiv hφ₂.equiv
  refine areHomeomorphicTopologies_iff.mpr ⟨e, isTopologyHomeomorph_iff.mpr ⟨e.bijective, ?_⟩⟩
  intro X hX
  refine ⟨fun hmem ↦ ?_,
    imageSub_unionCongrEquiv_mem_wSum hτ₁₁ hτ₂₁ hd₁ hd₂ hφ₁ hφ₂⟩
  have hsymm_mem := imageSub_unionCongrEquiv_mem_wSum hτ₁₂ hτ₂₂ hd₂ hd₁ hφ₁.symm hφ₂.symm hmem
  have heq₁ : hφ₁.symm.equiv = hφ₁.equiv.symm := Equiv.ext fun x ↦ hφ₁.symm.equiv_apply x
  have heq₂ : hφ₂.symm.equiv = hφ₂.equiv.symm := Equiv.ext fun x ↦ hφ₂.symm.equiv_apply x
  rw [heq₁, heq₂, ← unionCongrEquiv_symm hd₁ hd₂ hφ₁.equiv hφ₂.equiv,
    ← imageSub_comp] at hsymm_mem
  have hcomp : (e.symm : ↥(E₁₂ ∪ E₂₂) → ↥(E₁₁ ∪ E₂₁)) ∘ (e : ↥(E₁₁ ∪ E₂₁) → ↥(E₁₂ ∪ E₂₂)) =
      _root_.id := funext fun x ↦ e.symm_apply_apply x
  rwa [hcomp, imageSub_id hX] at hsymm_mem

end CancellativityAndCongruence

end Papers.arxiv_2511_17263
