module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đorđe Mitrović, Gabriel Verret, "On
   transitive permutation groups with exponential graph growth", arXiv:2508.12588,
   https://arxiv.org/abs/2508.12588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalAction.Defs
public import Papers.arxiv_2508_12588.WreathSetup

import Mathlib.Data.Fintype.BigOperators

/-!
# Compatible Triples and the Locally-$L$ Subgroup $D$

Formalization of Section 3, Phases IV–V (`\label{compatible}`–`\label{Sigmav^f}`, Claims 1–5:
`\label{CompatibleTriples}`, `\label{NisaGroup}`, `\label{StabiliserInN}`,
`\label{LocalActionOfN}`, `\label{Ntildeprop}`) of Đorđe Mitrović and Gabriel Verret, *On transitive
permutation groups with exponential graph growth*, `arXiv:2508.12588` (2025):

1. **Phase IV**: Define compatible triples $[\alpha, \beta, s] \in L \times L \times S$, prove
   existence of compatible triples above every $s \in S$ (Claim 1), form the subgroup
   $N \le \mathrm{Aut}(\Lambda)$ (Claim 2), characterize the point-stabilizer $N_{(0, w)}$ for
   $w \in X_0$ (Claim 3), and prove that the local action $N_{(0, w)}^{\Lambda(0, w)}$ is
   permutation-isomorphic to $L$ (Claim 4).
2. **Phase V**: Adjoin the lifted bipartition-swapping involution $\overline{f}$ to form
   $D = \langle N, \overline{f} \rangle = N \rtimes \langle \overline{f} \rangle$, show
   $D_{(0, w)} = N_{(0, w)}$, and prove that $(\Lambda, D)$ is a locally-$L$ pair (Claim 5).

## Main declarations

* `Papers.arxiv_2508_12588.IsCompatibleTriple`: compatibility predicate (`\label{compatible}`) for
  $[\alpha, \beta, s]$.
* `Papers.arxiv_2508_12588.tripleIso`: automorphism of `lexGraph E.k D.Γ` induced by
  $(\alpha, \beta, s)$ (`\label{ElementsOfN}`).
* `Papers.arxiv_2508_12588.exists_compatibleTriple`: Claim 1 (`\label{CompatibleTriples}`).
* `Papers.arxiv_2508_12588.subgroupN`: the subgroup $N \le \mathrm{Aut}(\Lambda)$ (Claim 2,
  `\label{NisaGroup}`).
* `Papers.arxiv_2508_12588.mem_stabilizer_subgroupN_iff`: Claim 3 (`\label{StabiliserInN}`).
* `Papers.arxiv_2508_12588.isPermIso_localPermGroup_subgroupN`: Claim 4
  (`\label{LocalActionOfN}`).
* `Papers.arxiv_2508_12588.subgroupD`: the subgroup $D = \langle N, \overline{f} \rangle$.
* `Papers.arxiv_2508_12588.isLocallyPerm_subgroupD`: Claim 5 (`\label{Ntildeprop}`), showing
  `lexGraph E.k D.Γ` is locally-$L$ under `subgroupD E D`.

## Source correspondence

* Phase IV (`BlockComplement.tex`, lines 365–506): `IsCompatibleTriple`, `tripleIso`,
  `exists_compatibleTriple`, `subgroupN`, `mem_stabilizer_subgroupN_iff`,
  `isPermIso_localPermGroup_subgroupN`.
* Phase V (`BlockComplement.tex`, lines 508–560): `subgroupD`, `stabilizer_subgroupD_eq`,
  `isLocallyPerm_subgroupD`.
-/

@[expose] public section

namespace Papers.arxiv_2508_12588

open SimpleGraph

attribute [local instance] BipartiteCoverData.fintypeV BipartiteCoverData.decEqV
  BipartiteCoverData.decAdj

section PhasesIVandV

variable {Ω : Type*} [Finite Ω] {L : Subgroup (Equiv.Perm Ω)} {B : Set Ω}
  (E : BlockWreathEmbedding L B) (D : BipartiteCoverData E.baseHom.range)

/-! ### Phase IV: Compatible Triples and the Subgroup $N$ -/

/-- Compatibility condition (`\label{compatible}`) on $[\alpha, \beta, s] \in L \times L \times S$:
$s$ permutes the parts $X_i$ according to $a = \alpha^{\mathcal{B}}$ and $Y_i$ according to
$b = \beta^{\mathcal{B}}$. -/
def IsCompatibleTriple (α β : L) (s : D.S) : Prop :=
  (∀ i : Fin E.n, s.1.1 '' D.Xpart i = D.Xpart (E.baseHom α i)) ∧
    (∀ i : Fin E.n, s.1.1 '' D.Ypart i = D.Ypart (E.baseHom β i))

/-- Automorphism of $\Lambda = \Gamma[\overline{K_k}]$ induced by a triple $(\alpha, \beta, s)$
(`\label{ElementsOfN}`), written in left-action composition order so bubble permutations apply
before $\overline{s}$. -/
noncomputable def tripleIso (α β : L) (s : D.S) : lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ :=
  liftGraphIso E.k s.1.1 *
    ((Finset.univ : Finset (Fin E.n)).toList.map
      (fun i ↦ partBubblePerm (Γ := D.Γ) (E.fiberPerm α i) (D.Xpart i))).prod *
    ((Finset.univ : Finset (Fin E.n)).toList.map
      (fun i ↦ partBubblePerm (Γ := D.Γ) (E.fiberPerm β i) (D.Ypart i))).prod

private lemma prod_partBubblePerm_Xpart_apply_of_mem {a : Fin E.n → Equiv.Perm (Fin E.k)}
    {j : Fin E.n} {v : D.V} (hv : v ∈ D.Xpart j) (x : Fin E.k) :
    ((Finset.univ : Finset (Fin E.n)).toList.map
      (fun i ↦ partBubblePerm (Γ := D.Γ) (a i) (D.Xpart i))).prod (x, v) = (a j x, v) := by
  have hgen : ∀ (l : List (Fin E.n)), l.Nodup →
      (l.map (fun i ↦ partBubblePerm (Γ := D.Γ) (a i) (D.Xpart i))).prod (x, v) =
        (if j ∈ l then a j x else x, v) := by
    intro l hnodup
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.map_cons, List.prod_cons, RelIso.mul_apply, ih (List.nodup_cons.mp hnodup).2]
      by_cases hmj : m = j
      · subst hmj
        have hnot : m ∉ l := (List.nodup_cons.mp hnodup).1
        simp [hnot, partBubblePerm_apply_mem (a m) hv]
      · have hnot : v ∉ D.Xpart m :=
          Set.disjoint_right.mp (D.pairwiseDisjoint_Xpart hmj) hv
        rw [partBubblePerm_apply_notMem (a m) hnot]
        simp [Ne.symm hmj]
  simpa using hgen (Finset.univ : Finset (Fin E.n)).toList (Finset.nodup_toList _)

private lemma prod_partBubblePerm_Xpart_apply_of_Y {a : Fin E.n → Equiv.Perm (Fin E.k)}
    {v : D.V} (hv : v ∈ D.Y) (x : Fin E.k) :
    ((Finset.univ : Finset (Fin E.n)).toList.map
      (fun i ↦ partBubblePerm (Γ := D.Γ) (a i) (D.Xpart i))).prod (x, v) = (x, v) := by
  have hgen : ∀ (l : List (Fin E.n)),
      (l.map (fun i ↦ partBubblePerm (Γ := D.Γ) (a i) (D.Xpart i))).prod (x, v) = (x, v) := by
    intro l
    induction l with
    | nil => rfl
    | cons m l ih =>
      rw [List.map_cons, List.prod_cons, RelIso.mul_apply, ih]
      have hnot : v ∉ D.Xpart m := by
        intro hmem
        have hvX : v ∈ D.X := D.iUnion_Xpart ▸ Set.mem_iUnion.mpr ⟨m, hmem⟩
        exact Set.disjoint_left.mp D.bipartiteWith.disjoint hvX hv
      exact partBubblePerm_apply_notMem (a m) hnot x
  exact hgen (Finset.univ : Finset (Fin E.n)).toList

private lemma prod_partBubblePerm_Ypart_apply_of_mem {b : Fin E.n → Equiv.Perm (Fin E.k)}
    {j : Fin E.n} {v : D.V} (hv : v ∈ D.Ypart j) (x : Fin E.k) :
    ((Finset.univ : Finset (Fin E.n)).toList.map
      (fun i ↦ partBubblePerm (Γ := D.Γ) (b i) (D.Ypart i))).prod (x, v) = (b j x, v) := by
  have hgen : ∀ (l : List (Fin E.n)), l.Nodup →
      (l.map (fun i ↦ partBubblePerm (Γ := D.Γ) (b i) (D.Ypart i))).prod (x, v) =
        (if j ∈ l then b j x else x, v) := by
    intro l hnodup
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.map_cons, List.prod_cons, RelIso.mul_apply, ih (List.nodup_cons.mp hnodup).2]
      by_cases hmj : m = j
      · subst hmj
        have hnot : m ∉ l := (List.nodup_cons.mp hnodup).1
        simp [hnot, partBubblePerm_apply_mem (b m) hv]
      · have hnot : v ∉ D.Ypart m :=
          Set.disjoint_right.mp (D.pairwiseDisjoint_Ypart hmj) hv
        rw [partBubblePerm_apply_notMem (b m) hnot]
        simp [Ne.symm hmj]
  simpa using hgen (Finset.univ : Finset (Fin E.n)).toList (Finset.nodup_toList _)

private lemma prod_partBubblePerm_Ypart_apply_of_X {b : Fin E.n → Equiv.Perm (Fin E.k)}
    {v : D.V} (hv : v ∈ D.X) (x : Fin E.k) :
    ((Finset.univ : Finset (Fin E.n)).toList.map
      (fun i ↦ partBubblePerm (Γ := D.Γ) (b i) (D.Ypart i))).prod (x, v) = (x, v) := by
  have hgen : ∀ (l : List (Fin E.n)),
      (l.map (fun i ↦ partBubblePerm (Γ := D.Γ) (b i) (D.Ypart i))).prod (x, v) = (x, v) := by
    intro l
    induction l with
    | nil => rfl
    | cons m l ih =>
      rw [List.map_cons, List.prod_cons, RelIso.mul_apply, ih]
      have hnot : v ∉ D.Ypart m := by
        intro hmem
        have hvY : v ∈ D.Y := D.iUnion_Ypart ▸ Set.mem_iUnion.mpr ⟨m, hmem⟩
        exact Set.disjoint_left.mp D.bipartiteWith.disjoint hv hvY
      exact partBubblePerm_apply_notMem (b m) hnot x
  exact hgen (Finset.univ : Finset (Fin E.n)).toList

/-- Pointwise evaluation of `tripleIso E D α β s` on vertices in $X_j$. -/
theorem tripleIso_apply_of_mem_Xpart (α β : L) (s : D.S) {j : Fin E.n} {v : D.V}
    (hv : v ∈ D.Xpart j) (x : Fin E.k) :
    tripleIso E D α β s (x, v) = (E.fiberPerm α j x, s.1.1 v) := by
  have hvX : v ∈ D.X := D.iUnion_Xpart ▸ Set.mem_iUnion.mpr ⟨j, hv⟩
  change liftGraphIso E.k s.1.1
    (((Finset.univ : Finset (Fin E.n)).toList.map
        (fun i ↦ partBubblePerm (Γ := D.Γ) (E.fiberPerm α i) (D.Xpart i))).prod
      (((Finset.univ : Finset (Fin E.n)).toList.map
        (fun i ↦ partBubblePerm (Γ := D.Γ) (E.fiberPerm β i) (D.Ypart i))).prod (x, v))) = _
  rw [prod_partBubblePerm_Ypart_apply_of_X E D hvX x,
    prod_partBubblePerm_Xpart_apply_of_mem E D hv x]
  rfl

/-- Pointwise evaluation of `tripleIso E D α β s` on vertices in $Y_j$. -/
theorem tripleIso_apply_of_mem_Ypart (α β : L) (s : D.S) {j : Fin E.n} {v : D.V}
    (hv : v ∈ D.Ypart j) (x : Fin E.k) :
    tripleIso E D α β s (x, v) = (E.fiberPerm β j x, s.1.1 v) := by
  have hvY : v ∈ D.Y := D.iUnion_Ypart ▸ Set.mem_iUnion.mpr ⟨j, hv⟩
  change liftGraphIso E.k s.1.1
    (((Finset.univ : Finset (Fin E.n)).toList.map
        (fun i ↦ partBubblePerm (Γ := D.Γ) (E.fiberPerm α i) (D.Xpart i))).prod
      (((Finset.univ : Finset (Fin E.n)).toList.map
        (fun i ↦ partBubblePerm (Γ := D.Γ) (E.fiberPerm β i) (D.Ypart i))).prod (x, v))) = _
  rw [prod_partBubblePerm_Ypart_apply_of_mem E D hv x,
    prod_partBubblePerm_Xpart_apply_of_Y E D hvY (E.fiberPerm β j x)]
  rfl

/-- Every vertex $v \in V(\Gamma)$ belongs either to $X_j$ or to $Y_j$ for some $j$. -/
lemma mem_Xpart_or_Ypart (v : D.V) :
    (∃ j : Fin E.n, v ∈ D.Xpart j) ∨ (∃ j : Fin E.n, v ∈ D.Ypart j) := by
  have hv : v ∈ D.X ∪ D.Y := by rw [D.union_XY]; trivial
  rcases hv with hvX | hvY
  · rw [← D.iUnion_Xpart, Set.mem_iUnion] at hvX
    exact Or.inl hvX
  · rw [← D.iUnion_Ypart, Set.mem_iUnion] at hvY
    exact Or.inr hvY

/-- **Claim 1 (`\label{CompatibleTriples}`)**: for every $s \in S$, there exist
$\alpha, \beta \in L$ such that $[\alpha, \beta, s]$ is a compatible triple. -/
theorem exists_compatibleTriple (s : D.S) : ∃ α β : L, IsCompatibleTriple E D α β s := by
  obtain ⟨α, hα⟩ := (D.toProd s).1.2
  obtain ⟨β, hβ⟩ := (D.toProd s).2.2
  refine ⟨α, β, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [D.s_image_Xpart s i, hα]
  · rw [D.s_image_Ypart s i, hβ]

/-- Identity triple $(1, 1, 1)$ is compatible and induces `1`. -/
theorem isCompatibleTriple_one : IsCompatibleTriple E D 1 1 1 := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp

@[simp]
theorem tripleIso_one : tripleIso E D 1 1 1 = 1 := by
  ext ⟨x, v⟩ <;> rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
  · rw [tripleIso_apply_of_mem_Xpart E D 1 1 1 hv x]; simp
  · rw [tripleIso_apply_of_mem_Ypart E D 1 1 1 hv x]; simp
  · rw [tripleIso_apply_of_mem_Xpart E D 1 1 1 hv x]; rfl
  · rw [tripleIso_apply_of_mem_Ypart E D 1 1 1 hv x]; rfl

/-- Product of two compatible triples is compatible and induces the product automorphism
(`\label{ProductInN}`). -/
theorem isCompatibleTriple_mul {α β γ δ : L} {s t : D.S}
    (h1 : IsCompatibleTriple E D α β s) (h2 : IsCompatibleTriple E D γ δ t) :
    IsCompatibleTriple E D (α * γ) (β * δ) (s * t) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · calc
      (s * t).1.1 '' D.Xpart i = s.1.1 '' (t.1.1 '' D.Xpart i) := by
        ext v; simp [Set.mem_image, RelIso.mul_apply]
      _ = s.1.1 '' D.Xpart (E.baseHom γ i) := by rw [h2.1 i]
      _ = D.Xpart (E.baseHom α (E.baseHom γ i)) := h1.1 _
      _ = D.Xpart (E.baseHom (α * γ) i) := by simp
  · calc
      (s * t).1.1 '' D.Ypart i = s.1.1 '' (t.1.1 '' D.Ypart i) := by
        ext v; simp [Set.mem_image, RelIso.mul_apply]
      _ = s.1.1 '' D.Ypart (E.baseHom δ i) := by rw [h2.2 i]
      _ = D.Ypart (E.baseHom β (E.baseHom δ i)) := h1.2 _
      _ = D.Ypart (E.baseHom (β * δ) i) := by simp

theorem tripleIso_mul_of_compatible {α β γ δ : L} {s t : D.S}
    (h2 : IsCompatibleTriple E D γ δ t) :
    tripleIso E D α β s * tripleIso E D γ δ t = tripleIso E D (α * γ) (β * δ) (s * t) := by
  ext ⟨x, v⟩
  · rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
    · have htv : t.1.1 v ∈ D.Xpart (E.baseHom γ j) := h2.1 j ▸ ⟨v, hv, rfl⟩
      rw [RelIso.mul_apply, tripleIso_apply_of_mem_Xpart E D γ δ t hv x,
        tripleIso_apply_of_mem_Xpart E D α β s htv _,
        tripleIso_apply_of_mem_Xpart E D (α * γ) (β * δ) (s * t) hv x, E.fiberPerm_mul]
      rfl
    · have htv : t.1.1 v ∈ D.Ypart (E.baseHom δ j) := h2.2 j ▸ ⟨v, hv, rfl⟩
      rw [RelIso.mul_apply, tripleIso_apply_of_mem_Ypart E D γ δ t hv x,
        tripleIso_apply_of_mem_Ypart E D α β s htv _,
        tripleIso_apply_of_mem_Ypart E D (α * γ) (β * δ) (s * t) hv x, E.fiberPerm_mul]
      rfl
  · rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
    · have htv : t.1.1 v ∈ D.Xpart (E.baseHom γ j) := h2.1 j ▸ ⟨v, hv, rfl⟩
      rw [RelIso.mul_apply, tripleIso_apply_of_mem_Xpart E D γ δ t hv x,
        tripleIso_apply_of_mem_Xpart E D α β s htv _,
        tripleIso_apply_of_mem_Xpart E D (α * γ) (β * δ) (s * t) hv x]
      rfl
    · have htv : t.1.1 v ∈ D.Ypart (E.baseHom δ j) := h2.2 j ▸ ⟨v, hv, rfl⟩
      rw [RelIso.mul_apply, tripleIso_apply_of_mem_Ypart E D γ δ t hv x,
        tripleIso_apply_of_mem_Ypart E D α β s htv _,
        tripleIso_apply_of_mem_Ypart E D (α * γ) (β * δ) (s * t) hv x]
      rfl

/-- Inverse of a compatible triple is compatible and induces the inverse automorphism. -/
theorem isCompatibleTriple_inv {α β : L} {s : D.S} (h : IsCompatibleTriple E D α β s) :
    IsCompatibleTriple E D α⁻¹ β⁻¹ s⁻¹ := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 : s.1.1 '' D.Xpart ((E.baseHom α)⁻¹ i) = D.Xpart i := by
      simpa using h.1 ((E.baseHom α)⁻¹ i)
    rw [map_inv]
    ext v
    simp only [Set.mem_image]
    refine ⟨?_, fun hv ↦ ⟨s.1.1 v, ?_, RelIso.symm_apply_apply s.1.1 v⟩⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← h1] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      change s.1.1.symm (s.1.1 w) ∈ D.Xpart ((E.baseHom α)⁻¹ i)
      rwa [RelIso.symm_apply_apply]
    · rw [← h1]
      exact ⟨v, hv, rfl⟩
  · have h1 : s.1.1 '' D.Ypart ((E.baseHom β)⁻¹ i) = D.Ypart i := by
      simpa using h.2 ((E.baseHom β)⁻¹ i)
    rw [map_inv]
    ext v
    simp only [Set.mem_image]
    refine ⟨?_, fun hv ↦ ⟨s.1.1 v, ?_, RelIso.symm_apply_apply s.1.1 v⟩⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← h1] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      change s.1.1.symm (s.1.1 w) ∈ D.Ypart ((E.baseHom β)⁻¹ i)
      rwa [RelIso.symm_apply_apply]
    · rw [← h1]
      exact ⟨v, hv, rfl⟩

/-- **Claim 2 (`\label{NisaGroup}`)**: the set $N$ of automorphisms induced by compatible triples
forms a subgroup of $\mathrm{Aut}(\Lambda)$. -/
noncomputable def subgroupN : Subgroup (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) where
  carrier := { φ | ∃ (α β : L) (s : D.S), IsCompatibleTriple E D α β s ∧ tripleIso E D α β s = φ }
  one_mem' := ⟨1, 1, 1, isCompatibleTriple_one E D, tripleIso_one E D⟩
  mul_mem' := by
    rintro _ _ ⟨α, β, s, h1, rfl⟩ ⟨γ, δ, t, h2, rfl⟩
    exact ⟨α * γ, β * δ, s * t, isCompatibleTriple_mul E D h1 h2,
      (tripleIso_mul_of_compatible E D (α := α) (β := β) (s := s) h2).symm⟩
  inv_mem' := by
    rintro _ ⟨α, β, s, h, rfl⟩
    refine ⟨α⁻¹, β⁻¹, s⁻¹, isCompatibleTriple_inv E D h, ?_⟩
    apply mul_left_cancel (a := tripleIso E D α β s)
    rw [tripleIso_mul_of_compatible E D (α := α) (β := β) (s := s)
        (isCompatibleTriple_inv E D h),
      mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, tripleIso_one, mul_inv_cancel]

/-- **Claim 3 (`\label{StabiliserInN}`)**: characterization of the point-stabilizer $N_{(0, w)}$
for $w \in X_0$. -/
theorem mem_stabilizer_subgroupN_iff {w : D.V} (hw : w ∈ D.Xpart ⟨0, by have := E.hn; omega⟩)
    (φ : subgroupN E D) :
    φ ∈ MulAction.stabilizer (subgroupN E D) ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V) ↔
      ∃ (α β : L) (s : D.S),
        IsCompatibleTriple E D α β s ∧
          tripleIso E D α β s = φ.1 ∧
            E.fiberPerm α ⟨0, by have := E.hn; omega⟩ ⟨0, by have := E.hk; omega⟩ =
              ⟨0, by have := E.hk; omega⟩ ∧
            s.1.1 w = w := by
  obtain ⟨α, β, s, hcomp, hφ⟩ := φ.2
  refine ⟨fun hstab ↦ ?_, ?_⟩
  · have hact : φ.1 (⟨0, by have := E.hk; omega⟩, w) = (⟨0, by have := E.hk; omega⟩, w) := hstab
    rw [← hφ, tripleIso_apply_of_mem_Xpart E D α β s hw] at hact
    have hp := Prod.ext_iff.mp hact
    exact ⟨α, β, s, hcomp, hφ, hp.1, hp.2⟩
  · rintro ⟨α', β', s', _, hφ', hfix_x, hfix_w⟩
    change φ.1 (⟨0, by have := E.hk; omega⟩, w) = (⟨0, by have := E.hk; omega⟩, w)
    rw [← hφ', tripleIso_apply_of_mem_Xpart E D α' β' s' hw, hfix_x, hfix_w]

/-- **Claim 4 (`\label{LocalActionOfN}`)**: for $w \in X_0$, the local action of $N_{(0, w)}$ on
$\Lambda(0, w)$ is permutation-isomorphic to $L$. -/
theorem isPermIso_localPermGroup_subgroupN {w : D.V}
    (hw : w ∈ D.Xpart ⟨0, by have := E.hn; omega⟩) :
    Equiv.Perm.IsPermIso
      ((lexGraph E.k D.Γ).localPermGroup (subgroupN E D)
        (⟨0, by have := E.hk; omega⟩, w)) L := by
  classical
  have hk0 : 0 < E.k := by have := E.hk; omega
  have hn0 : 0 < E.n := by have := E.hn; omega
  have hwX : w ∈ D.X := D.iUnion_Xpart ▸ Set.mem_iUnion.mpr ⟨⟨0, hn0⟩, hw⟩
  let u : Fin E.n → D.V := fun q ↦ Classical.choose (D.existsUnique_adj_Ypart w hwX q).exists
  have hu_mem : ∀ q : Fin E.n, u q ∈ D.Ypart q := fun q ↦
    (Classical.choose_spec (D.existsUnique_adj_Ypart w hwX q).exists).1
  have hu_adj : ∀ q : Fin E.n, D.Γ.Adj w (u q) := fun q ↦
    (Classical.choose_spec (D.existsUnique_adj_Ypart w hwX q).exists).2
  have hu_uniq : ∀ (q : Fin E.n) (y : D.V), y ∈ D.Ypart q → D.Γ.Adj w y → y = u q := by
    intro q y hy hadj
    exact (D.existsUnique_adj_Ypart w hwX q).unique ⟨hy, hadj⟩ ⟨hu_mem q, hu_adj q⟩
  let toNbr : Fin E.k × Fin E.n → (lexGraph E.k D.Γ).neighborSet (⟨0, hk0⟩, w) :=
    fun p ↦ ⟨(p.1, u p.2), hu_adj p.2⟩
  have htoNbr_inj : Function.Injective toNbr := by
    rintro ⟨x₁, q₁⟩ ⟨x₂, q₂⟩ hEq
    have hp := Prod.ext_iff.mp (congrArg Subtype.val hEq)
    have huq : u q₁ = u q₂ := hp.2
    have hq : q₁ = q₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (D.pairwiseDisjoint_Ypart hne) (hu_mem q₁) (huq ▸ hu_mem q₂)
    exact Prod.ext hp.1 hq
  have htoNbr_surj : Function.Surjective toNbr := by
    rintro ⟨⟨x, y⟩, hy_adj⟩
    have hy_adj' : D.Γ.Adj w y := hy_adj
    have hyY : y ∈ D.Y := by
      rcases D.bipartiteWith.2 hy_adj' with ⟨_, hy⟩ | ⟨hwY, _⟩
      · exact hy
      · exact (Set.disjoint_left.mp D.bipartiteWith.disjoint hwX hwY).elim
    rw [← D.iUnion_Ypart, Set.mem_iUnion] at hyY
    obtain ⟨q, hyq⟩ := hyY
    refine ⟨(x, q), Subtype.ext (Prod.ext rfl ?_)⟩
    exact (hu_uniq q y hyq hy_adj').symm
  obtain ⟨nbrEquiv, hnbr_symm⟩ :
      ∃ e : (lexGraph E.k D.Γ).neighborSet (⟨0, hk0⟩, w) ≃ Ω,
        ∀ (x : Fin E.k) (q : Fin E.n), e.symm (E.coord (x, q)) = toNbr (x, q) := by
    let f : Fin E.k × Fin E.n ≃ (lexGraph E.k D.Γ).neighborSet (⟨0, hk0⟩, w) :=
      Equiv.ofBijective toNbr ⟨htoNbr_inj, htoNbr_surj⟩
    refine ⟨f.symm.trans E.coord, fun x q ↦ ?_⟩
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    rfl
  let targetSub : Subgroup (Equiv.Perm Ω) :=
    ((lexGraph E.k D.Γ).localPermGroup (subgroupN E D) (⟨0, hk0⟩, w)).map
      nbrEquiv.permCongrHom.toMonoidHom
  have htarget_eq : targetSub = L := by
    ext σ
    simp only [targetSub, Subgroup.mem_map, SimpleGraph.mem_localPermGroup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      obtain ⟨α, β, s, hcomp, hφ, _, hfix_w⟩ :=
        (mem_stabilizer_subgroupN_iff E D hw g.1).mp g.2
      suffices h : nbrEquiv.permCongr (MulAction.toPerm g) = β.1 by
        change nbrEquiv.permCongr (MulAction.toPerm g) ∈ L
        rw [h]; exact β.2
      ext ω
      obtain ⟨⟨x, q⟩, rfl⟩ := E.coord.surjective ω
      rw [Equiv.permCongr_apply, hnbr_symm]
      have hact : g.1.1 (x, u q) = (E.fiberPerm β q x, s.1.1 (u q)) := by
        rw [← hφ, tripleIso_apply_of_mem_Ypart E D α β s (hu_mem q) x]
      have hsu : s.1.1 (u q) = u (E.baseHom β q) := by
        apply hu_uniq (E.baseHom β q) (s.1.1 (u q))
        · rw [← hcomp.2 q]; exact ⟨u q, hu_mem q, rfl⟩
        · have hadj_s : D.Γ.Adj (s.1.1 w) (s.1.1 (u q)) := s.1.1.map_rel_iff.mpr (hu_adj q)
          rwa [hfix_w] at hadj_s
      have hval : (MulAction.toPerm g (toNbr (x, q))).1 =
          (toNbr (E.fiberPerm β q x, E.baseHom β q)).1 := by
        change g.1.1 (x, u q) = (E.fiberPerm β q x, u (E.baseHom β q))
        rw [hact, hsu]
      have hsub_eq : MulAction.toPerm g (toNbr (x, q)) = toNbr (E.fiberPerm β q x, E.baseHom β q) :=
        Subtype.ext hval
      rw [hsub_eq]
      have hfwd : nbrEquiv (toNbr (E.fiberPerm β q x, E.baseHom β q)) =
          E.coord (E.fiberPerm β q x, E.baseHom β q) := by
        apply nbrEquiv.symm.injective
        rw [Equiv.symm_apply_apply, hnbr_symm]
      rw [hfwd, ← E.smul_coord]
      rfl
    · intro hσL
      let β : L := ⟨σ, hσL⟩
      obtain ⟨s, hs_fix, hs_prod⟩ := D.exists_stabilizer_toProd w hwX ⟨E.baseHom β, ⟨β, rfl⟩⟩
      have hcomp : IsCompatibleTriple E D 1 β s := by
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · rw [D.s_image_Xpart s i, hs_prod]; simp
        · rw [D.s_image_Ypart s i, hs_prod]
      have hg₀_mem : tripleIso E D 1 β s ∈ subgroupN E D := ⟨1, β, s, hcomp, rfl⟩
      let g₀ : subgroupN E D := ⟨tripleIso E D 1 β s, hg₀_mem⟩
      have hg₀_stab :
          g₀ ∈ MulAction.stabilizer (subgroupN E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V) := by
        rw [mem_stabilizer_subgroupN_iff E D hw]
        refine ⟨1, β, s, hcomp, rfl, ?_, hs_fix⟩
        simp
      let σ₀ : Equiv.Perm ((lexGraph E.k D.Γ).neighborSet (⟨0, hk0⟩, w)) :=
        MulAction.toPerm (⟨g₀, hg₀_stab⟩ :
          MulAction.stabilizer (subgroupN E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V))
      refine ⟨σ₀, ⟨⟨g₀, hg₀_stab⟩, rfl⟩, ?_⟩
      change nbrEquiv.permCongr σ₀ = σ
      ext ω
      obtain ⟨⟨x, q⟩, rfl⟩ := E.coord.surjective ω
      rw [Equiv.permCongr_apply, hnbr_symm]
      have hact : g₀.1 (x, u q) = (E.fiberPerm β q x, s.1.1 (u q)) :=
        tripleIso_apply_of_mem_Ypart E D 1 β s (hu_mem q) x
      have hsu : s.1.1 (u q) = u (E.baseHom β q) := by
        apply hu_uniq (E.baseHom β q) (s.1.1 (u q))
        · rw [← hcomp.2 q]; exact ⟨u q, hu_mem q, rfl⟩
        · have hadj_s : D.Γ.Adj (s.1.1 w) (s.1.1 (u q)) := s.1.1.map_rel_iff.mpr (hu_adj q)
          rwa [hs_fix] at hadj_s
      have hsub_eq : σ₀ (toNbr (x, q)) = toNbr (E.fiberPerm β q x, E.baseHom β q) := by
        apply Subtype.ext
        change g₀.1 (x, u q) = (E.fiberPerm β q x, u (E.baseHom β q))
        rw [hact, hsu]
      rw [hsub_eq]
      have hfwd : nbrEquiv (toNbr (E.fiberPerm β q x, E.baseHom β q)) =
          E.coord (E.fiberPerm β q x, E.baseHom β q) := by
        apply nbrEquiv.symm.injective
        rw [Equiv.symm_apply_apply, hnbr_symm]
      rw [hfwd, ← E.smul_coord]
      rfl
  exact ⟨⟨nbrEquiv, htarget_eq⟩⟩

/-! ### Phase V: The Subgroup $D = \langle N, \overline{f} \rangle$ -/

/-- The subgroup $D = \langle N, \overline{f} \rangle \le \mathrm{Aut}(\Lambda)$
(`\label{Ntildedef}`). -/
noncomputable def subgroupD : Subgroup (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) :=
  subgroupN E D ⊔ Subgroup.zpowers (liftGraphIso E.k D.f.1)

/-- Conjugating `tripleIso E D α β s` by $\overline{f}$ yields `tripleIso E D β α (f s f⁻¹)`
(`\label{Nconjbyf}`). -/
theorem liftGraphIso_f_conj_tripleIso (α β : L) (s : D.S) :
    liftGraphIso E.k D.f.1 * tripleIso E D α β s * (liftGraphIso E.k D.f.1)⁻¹ =
      tripleIso E D β α ⟨D.f * s * D.f⁻¹, D.f_conj_S s s.2⟩ := by
  have hf_inv : (liftGraphIso E.k D.f.1)⁻¹ = liftGraphIso E.k D.f.1 := by
    rw [liftGraphIso_inv]
    congr 1
    exact Subtype.ext_iff.mp (inv_eq_of_mul_eq_one_right D.f_sq)
  have hf_invG : D.f⁻¹ = D.f := inv_eq_of_mul_eq_one_right D.f_sq
  ext ⟨x, v⟩
  · have hinv_pt : (liftGraphIso E.k D.f.1)⁻¹ (x, v) = (x, D.f.1 v) := by
      rw [hf_inv]; rfl
    rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
    · have hfv : D.f.1 v ∈ D.Ypart j := D.f_image_Xpart j ▸ ⟨v, hv, rfl⟩
      rw [RelIso.mul_apply, RelIso.mul_apply, hinv_pt,
        tripleIso_apply_of_mem_Ypart E D α β s hfv x,
        liftGraphIso_apply, tripleIso_apply_of_mem_Xpart E D β α _ hv x]
    · have hfv : D.f.1 v ∈ D.Xpart j := D.f_image_Ypart j ▸ ⟨v, hv, rfl⟩
      rw [RelIso.mul_apply, RelIso.mul_apply, hinv_pt,
        tripleIso_apply_of_mem_Xpart E D α β s hfv x,
        liftGraphIso_apply, tripleIso_apply_of_mem_Ypart E D β α _ hv x]
  · have hinv_pt : (liftGraphIso E.k D.f.1)⁻¹ (x, v) = (x, D.f.1 v) := by
      rw [hf_inv]; rfl
    have hfsf : (⟨D.f * s * D.f⁻¹, D.f_conj_S s s.2⟩ : D.S).1.1 v = D.f.1 (s.1.1 (D.f.1 v)) := by
      change (D.f * s * D.f⁻¹).1.1 v = D.f.1 (s.1.1 (D.f.1 v))
      rw [hf_invG]
      rfl
    rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
    · have hfv : D.f.1 v ∈ D.Ypart j := D.f_image_Xpart j ▸ ⟨v, hv, rfl⟩
      rw [RelIso.mul_apply, RelIso.mul_apply, hinv_pt,
        tripleIso_apply_of_mem_Ypart E D α β s hfv x,
        liftGraphIso_apply, tripleIso_apply_of_mem_Xpart E D β α _ hv x]
      exact hfsf.symm
    · have hfv : D.f.1 v ∈ D.Xpart j := D.f_image_Ypart j ▸ ⟨v, hv, rfl⟩
      rw [RelIso.mul_apply, RelIso.mul_apply, hinv_pt,
        tripleIso_apply_of_mem_Xpart E D α β s hfv x,
        liftGraphIso_apply, tripleIso_apply_of_mem_Ypart E D β α _ hv x]
      exact hfsf.symm

/-- Compatibility of $[\beta, \alpha, f s f^{-1}]$ whenever $[\alpha, \beta, s]$ is compatible. -/
theorem isCompatibleTriple_conj_f {α β : L} {s : D.S} (h : IsCompatibleTriple E D α β s) :
    IsCompatibleTriple E D β α ⟨D.f * s * D.f⁻¹, D.f_conj_S s s.2⟩ := by
  have hf_inv : D.f⁻¹ = D.f := inv_eq_of_mul_eq_one_right D.f_sq
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · calc
      (D.f * s * D.f⁻¹).1.1 '' D.Xpart i
        = D.f.1 '' (s.1.1 '' (D.f.1 '' D.Xpart i)) := by
          rw [hf_inv]
          ext v; simp [Set.mem_image, RelIso.mul_apply]
      _ = D.f.1 '' (s.1.1 '' D.Ypart i) := by rw [D.f_image_Xpart i]
      _ = D.f.1 '' D.Ypart (E.baseHom β i) := by rw [h.2 i]
      _ = D.Xpart (E.baseHom β i) := D.f_image_Ypart _
  · calc
      (D.f * s * D.f⁻¹).1.1 '' D.Ypart i
        = D.f.1 '' (s.1.1 '' (D.f.1 '' D.Ypart i)) := by
          rw [hf_inv]
          ext v; simp [Set.mem_image, RelIso.mul_apply]
      _ = D.f.1 '' (s.1.1 '' D.Xpart i) := by rw [D.f_image_Ypart i]
      _ = D.f.1 '' D.Xpart (E.baseHom α i) := by rw [h.1 i]
      _ = D.Ypart (E.baseHom α i) := D.f_image_Xpart _

/-- Explicit coset decomposition of $D = N \cup N \overline{f}$. -/
theorem mem_subgroupD_iff (φ : lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) :
    φ ∈ subgroupD E D ↔ φ ∈ subgroupN E D ∨ φ * liftGraphIso E.k D.f.1 ∈ subgroupN E D := by
  have hf_sq : liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1 = 1 := by
    rw [← liftGraphIso_mul]
    have h1 : D.f.1 * D.f.1 = 1 := Subtype.ext_iff.mp D.f_sq
    rw [h1, liftGraphIso_one]
  have hf_inv : (liftGraphIso E.k D.f.1)⁻¹ = liftGraphIso E.k D.f.1 :=
    inv_eq_of_mul_eq_one_right hf_sq
  have hconj : ∀ n ∈ subgroupN E D,
      liftGraphIso E.k D.f.1 * n * liftGraphIso E.k D.f.1 ∈ subgroupN E D := by
    rintro _ ⟨α, β, s, hcomp, rfl⟩
    have heq : liftGraphIso E.k D.f.1 * tripleIso E D α β s * liftGraphIso E.k D.f.1 =
        tripleIso E D β α ⟨D.f * s * D.f⁻¹, D.f_conj_S s s.2⟩ := by
      calc
        liftGraphIso E.k D.f.1 * tripleIso E D α β s * liftGraphIso E.k D.f.1
          = liftGraphIso E.k D.f.1 * tripleIso E D α β s * (liftGraphIso E.k D.f.1)⁻¹ := by
            rw [hf_inv]
        _ = tripleIso E D β α ⟨D.f * s * D.f⁻¹, D.f_conj_S s s.2⟩ :=
            liftGraphIso_f_conj_tripleIso E D α β s
    rw [heq]
    exact ⟨β, α, ⟨D.f * s * D.f⁻¹, D.f_conj_S s s.2⟩, isCompatibleTriple_conj_f E D hcomp, rfl⟩
  let K : Subgroup (lexGraph E.k D.Γ ≃g lexGraph E.k D.Γ) :=
    { carrier := { ψ | ψ ∈ subgroupN E D ∨ ψ * liftGraphIso E.k D.f.1 ∈ subgroupN E D }
      one_mem' := Or.inl (subgroupN E D).one_mem
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb)
        · exact Or.inl ((subgroupN E D).mul_mem ha hb)
        · right
          have h1 : a * (b * liftGraphIso E.k D.f.1) ∈ subgroupN E D :=
            (subgroupN E D).mul_mem ha hb
          simpa [mul_assoc] using h1
        · right
          have h1 : (a * liftGraphIso E.k D.f.1) *
              (liftGraphIso E.k D.f.1 * b * liftGraphIso E.k D.f.1) ∈ subgroupN E D :=
            (subgroupN E D).mul_mem ha (hconj b hb)
          have h2 : (a * liftGraphIso E.k D.f.1) *
              (liftGraphIso E.k D.f.1 * b * liftGraphIso E.k D.f.1) =
              a * b * liftGraphIso E.k D.f.1 := by
            calc
              a * liftGraphIso E.k D.f.1 * (liftGraphIso E.k D.f.1 * b * liftGraphIso E.k D.f.1)
                = a * (liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1) * b *
                    liftGraphIso E.k D.f.1 := by simp [mul_assoc]
              _ = a * b * liftGraphIso E.k D.f.1 := by rw [hf_sq, mul_one]
          rwa [h2] at h1
        · left
          have h1 : (a * liftGraphIso E.k D.f.1) *
              (liftGraphIso E.k D.f.1 * (b * liftGraphIso E.k D.f.1) *
                liftGraphIso E.k D.f.1) ∈ subgroupN E D :=
            (subgroupN E D).mul_mem ha (hconj _ hb)
          have h2 : (a * liftGraphIso E.k D.f.1) *
              (liftGraphIso E.k D.f.1 * (b * liftGraphIso E.k D.f.1) *
                liftGraphIso E.k D.f.1) = a * b := by
            calc
              a * liftGraphIso E.k D.f.1 *
                  (liftGraphIso E.k D.f.1 * (b * liftGraphIso E.k D.f.1) * liftGraphIso E.k D.f.1)
                = a * (liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1) * b *
                    (liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1) := by simp [mul_assoc]
              _ = a * b := by rw [hf_sq, mul_one, mul_one]
          rwa [h2] at h1
      inv_mem' := by
        rintro a (ha | ha)
        · exact Or.inl ((subgroupN E D).inv_mem ha)
        · right
          have h1 : liftGraphIso E.k D.f.1 * (a * liftGraphIso E.k D.f.1)⁻¹ *
              liftGraphIso E.k D.f.1 ∈ subgroupN E D :=
            hconj _ ((subgroupN E D).inv_mem ha)
          have h2 : liftGraphIso E.k D.f.1 * (a * liftGraphIso E.k D.f.1)⁻¹ *
              liftGraphIso E.k D.f.1 = a⁻¹ * liftGraphIso E.k D.f.1 := by
            rw [mul_inv_rev, hf_inv]
            calc
              liftGraphIso E.k D.f.1 * (liftGraphIso E.k D.f.1 * a⁻¹) * liftGraphIso E.k D.f.1
                = (liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1) * a⁻¹ *
                    liftGraphIso E.k D.f.1 := by simp [mul_assoc]
              _ = a⁻¹ * liftGraphIso E.k D.f.1 := by rw [hf_sq, one_mul]
          rwa [h2] at h1 }
  have hle : subgroupD E D ≤ K := by
    apply sup_le
    · intro x hx; exact Or.inl hx
    · rw [Subgroup.zpowers_le]
      right
      rw [hf_sq]
      exact (subgroupN E D).one_mem
  refine ⟨fun hφ ↦ hle hφ, fun hφ ↦ ?_⟩
  rcases hφ with hφ | hφ
  · exact Subgroup.mem_sup_left hφ
  · have h1 : (φ * liftGraphIso E.k D.f.1) * liftGraphIso E.k D.f.1 ∈ subgroupD E D :=
      (subgroupD E D).mul_mem (Subgroup.mem_sup_left hφ)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
    rwa [mul_assoc, hf_sq, mul_one] at h1

/-- Equation `\label{SameStabilisers}`: for $w \in X_0$, $D_{(0, w)} = N_{(0, w)}$ (under the
inclusion $N \le D$). -/
theorem mem_stabilizer_subgroupD_iff {w : D.V} (hw : w ∈ D.Xpart ⟨0, by have := E.hn; omega⟩)
    (φ : subgroupD E D) :
    φ ∈ MulAction.stabilizer (subgroupD E D) ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V) ↔
      ∃ hN : φ.1 ∈ subgroupN E D,
        (⟨φ.1, hN⟩ : subgroupN E D) ∈
          MulAction.stabilizer (subgroupN E D)
            ((⟨0, by have := E.hk; omega⟩, w) : Fin E.k × D.V) := by
  have hk0 : 0 < E.k := by have := E.hk; omega
  have hwX : w ∈ D.X := D.iUnion_Xpart ▸ Set.mem_iUnion.mpr ⟨⟨0, by have := E.hn; omega⟩, hw⟩
  refine ⟨fun hstab ↦ ?_, fun ⟨hN, hmem⟩ ↦ ?_⟩
  · have hfix : φ.1 (⟨0, hk0⟩, w) = (⟨0, hk0⟩, w) := hstab
    rcases (mem_subgroupD_iff E D φ.1).mp φ.2 with hN | hNf
    · exact ⟨hN, hfix⟩
    · exfalso
      obtain ⟨α, β, s, hcomp, hψ⟩ := hNf
      have hf_sq : liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1 = 1 := by
        rw [← liftGraphIso_mul]
        have h1 : D.f.1 * D.f.1 = 1 := Subtype.ext_iff.mp D.f_sq
        rw [h1, liftGraphIso_one]
      have hφ_eq : φ.1 = tripleIso E D α β s * liftGraphIso E.k D.f.1 := by
        calc
          φ.1 = φ.1 * (liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1) := by rw [hf_sq, mul_one]
          _ = (φ.1 * liftGraphIso E.k D.f.1) * liftGraphIso E.k D.f.1 := by rw [mul_assoc]
          _ = tripleIso E D α β s * liftGraphIso E.k D.f.1 := by rw [hψ]
      have hfw : D.f.1 w ∈ D.Ypart ⟨0, by have := E.hn; omega⟩ :=
        D.f_image_Xpart ⟨0, by have := E.hn; omega⟩ ▸ ⟨w, hw, rfl⟩
      have hact : φ.1 (⟨0, hk0⟩, w) = (E.fiberPerm β ⟨0, by have := E.hn; omega⟩ ⟨0, hk0⟩,
          s.1.1 (D.f.1 w)) := by
        rw [hφ_eq]
        exact tripleIso_apply_of_mem_Ypart E D α β s hfw ⟨0, hk0⟩
      rw [hfix] at hact
      have hw_eq : s.1.1 (D.f.1 w) = w := (Prod.ext_iff.mp hact).2.symm
      have hwY : w ∈ D.Y := by
        rw [← hw_eq, ← D.iUnion_Ypart, Set.mem_iUnion]
        refine ⟨E.baseHom β ⟨0, by have := E.hn; omega⟩, ?_⟩
        rw [← hcomp.2 ⟨0, by have := E.hn; omega⟩]
        exact ⟨D.f.1 w, hfw, rfl⟩
      exact Set.disjoint_left.mp D.bipartiteWith.disjoint hwX hwY
  · exact hmem

/-- **Claim 5 (`\label{Ntildeprop}`)**: $(\Lambda, D)$ is a locally-$L$ pair. -/
theorem isLocallyPerm_subgroupD [MulAction.IsPretransitive L Ω] :
    (lexGraph E.k D.Γ).IsLocallyPerm (subgroupD E D) L := by
  have hk0 : 0 < E.k := by have := E.hk; omega
  have hn0 : 0 < E.n := by have := E.hn; omega
  have hdeg : ∀ v : D.V, ∃ u : D.V, D.Γ.Adj v u := by
    intro v
    have hcard : (D.Γ.neighborFinset v).card = E.n := D.regular v
    have hne : (D.Γ.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, (D.Γ.mem_neighborFinset v u).mp hu⟩
  have hconn : (lexGraph E.k D.Γ).Connected := lexGraph_connected hk0 D.connected hdeg
  have hX0_ne : (D.Xpart ⟨0, hn0⟩).Nonempty := by
    have : Nonempty D.V := D.connected.nonempty
    have hv₀ : D.V := Classical.arbitrary D.V
    have hv_in : hv₀ ∈ D.X ∪ D.Y := by rw [D.union_XY]; trivial
    rcases hv_in with hvX | hvY
    · rw [← D.iUnion_Xpart, Set.mem_iUnion] at hvX
      obtain ⟨j, hvj⟩ := hvX
      have := E.isPretransitive_baseHom_range
      obtain ⟨b, hb⟩ := MulAction.exists_smul_eq E.baseHom.range j ⟨0, hn0⟩
      obtain ⟨α, hα⟩ := b.2
      obtain ⟨s, hs⟩ := D.toProd_surjective (⟨E.baseHom α, ⟨α, rfl⟩⟩, 1)
      have hj0 : E.baseHom α j = ⟨0, hn0⟩ :=
        (congrArg (fun p : Equiv.Perm (Fin E.n) ↦ p j) hα).trans hb
      have hsim : s.1.1 '' D.Xpart j = D.Xpart ⟨0, hn0⟩ := by
        rw [D.s_image_Xpart s j, hs]
        exact congrArg D.Xpart hj0
      rw [← hsim]
      exact ⟨s.1.1 hv₀, ⟨hv₀, hvj, rfl⟩⟩
    · rw [← D.iUnion_Ypart, Set.mem_iUnion] at hvY
      obtain ⟨j, hvj⟩ := hvY
      have := E.isPretransitive_baseHom_range
      obtain ⟨b, hb⟩ := MulAction.exists_smul_eq E.baseHom.range j ⟨0, hn0⟩
      obtain ⟨α, hα⟩ := b.2
      obtain ⟨s, hs⟩ := D.toProd_surjective (⟨E.baseHom α, ⟨α, rfl⟩⟩, 1)
      have hj0 : E.baseHom α j = ⟨0, hn0⟩ :=
        (congrArg (fun p : Equiv.Perm (Fin E.n) ↦ p j) hα).trans hb
      have hsim : s.1.1 '' D.Xpart j = D.Xpart ⟨0, hn0⟩ := by
        rw [D.s_image_Xpart s j, hs]
        exact congrArg D.Xpart hj0
      have hfw : D.f.1 hv₀ ∈ D.Xpart j := D.f_image_Ypart j ▸ ⟨hv₀, hvj, rfl⟩
      rw [← hsim]
      exact ⟨s.1.1 (D.f.1 hv₀), ⟨D.f.1 hv₀, hfw, rfl⟩⟩
  obtain ⟨w, hw⟩ := hX0_ne
  have hwX : w ∈ D.X := D.iUnion_Xpart ▸ Set.mem_iUnion.mpr ⟨⟨0, hn0⟩, hw⟩
  have hloc : Equiv.Perm.IsPermIso
      ((lexGraph E.k D.Γ).localPermGroup (subgroupD E D) (⟨0, hk0⟩, w)) L := by
    let ψ : MulAction.stabilizer (subgroupD E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V) ≃*
        MulAction.stabilizer (subgroupN E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V) :=
      { toFun := fun g ↦
          ⟨⟨g.1.1, ((mem_stabilizer_subgroupD_iff E D hw g.1).mp g.2).1⟩,
            ((mem_stabilizer_subgroupD_iff E D hw g.1).mp g.2).2⟩
        invFun := fun g ↦
          ⟨⟨g.1.1, Subgroup.mem_sup_left g.1.2⟩, g.2⟩
        left_inv := fun g ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun g ↦ Subtype.ext (Subtype.ext rfl)
        map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
    refine Equiv.Perm.IsPermIso.trans
      (Equiv.Perm.isPermIso_inducedPermGroup_of_surjective (Equiv.refl _) ψ.surjective ?_)
      (isPermIso_localPermGroup_subgroupN E D hw)
    intro g nbr
    apply Subtype.ext
    rfl
  have hbase_exists : ∀ φ : subgroupD E D,
      ∃ gG : D.G, ∀ (x : Fin E.k) (v : D.V), (φ.1 (x, v)).2 = gG.1 v := by
    intro φ
    rcases (mem_subgroupD_iff E D φ.1).mp φ.2 with ⟨α, β, s, _, hφ⟩ | hNf
    · refine ⟨s.1, fun x v ↦ ?_⟩
      rw [← hφ]
      rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
      · exact congrArg Prod.snd (tripleIso_apply_of_mem_Xpart E D α β s hv x)
      · exact congrArg Prod.snd (tripleIso_apply_of_mem_Ypart E D α β s hv x)
    · obtain ⟨α, β, s, _, hψf⟩ := hNf
      have hf_sq : liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1 = 1 := by
        rw [← liftGraphIso_mul]
        have h1 : D.f.1 * D.f.1 = 1 := Subtype.ext_iff.mp D.f_sq
        rw [h1, liftGraphIso_one]
      have hφ_eq : φ.1 = tripleIso E D α β s * liftGraphIso E.k D.f.1 := by
        calc
          φ.1 = φ.1 * (liftGraphIso E.k D.f.1 * liftGraphIso E.k D.f.1) := by rw [hf_sq, mul_one]
          _ = (φ.1 * liftGraphIso E.k D.f.1) * liftGraphIso E.k D.f.1 := by rw [mul_assoc]
          _ = tripleIso E D α β s * liftGraphIso E.k D.f.1 := by rw [hψf]
      refine ⟨s.1 * D.f, fun x v ↦ ?_⟩
      rcases mem_Xpart_or_Ypart E D (D.f.1 v) with ⟨j, hfv⟩ | ⟨j, hfv⟩
      · rw [hφ_eq]
        exact congrArg Prod.snd (tripleIso_apply_of_mem_Xpart E D α β s hfv x)
      · rw [hφ_eq]
        exact congrArg Prod.snd (tripleIso_apply_of_mem_Ypart E D α β s hfv x)
  obtain ⟨baseHomD, hbaseHomD_spec⟩ :
      ∃ f : subgroupD E D →* D.G,
        ∀ (φ : subgroupD E D) (x : Fin E.k) (v : D.V), (φ.1 (x, v)).2 = (f φ).1 v := by
    refine ⟨
      { toFun := fun φ ↦ Classical.choose (hbase_exists φ)
        map_one' := by
          apply Subtype.ext
          ext v
          exact (Classical.choose_spec (hbase_exists (1 : subgroupD E D)) ⟨0, hk0⟩ v).symm
        map_mul' := fun φ₁ φ₂ ↦ by
          apply Subtype.ext
          ext v
          have h12 := Classical.choose_spec (hbase_exists (φ₁ * φ₂)) ⟨0, hk0⟩ v
          have h2 := Classical.choose_spec (hbase_exists φ₂) ⟨0, hk0⟩ v
          have h1 := Classical.choose_spec (hbase_exists φ₁)
            (φ₂.1 (⟨0, hk0⟩, v)).1 (φ₂.1 (⟨0, hk0⟩, v)).2
          change (φ₁.1 (φ₂.1 (⟨0, hk0⟩, v))).2 = _ at h12
          rw [h1, h2] at h12
          exact h12.symm },
      fun φ x v ↦ Classical.choose_spec (hbase_exists φ) x v⟩
  have hbaseHomD_surj : Function.Surjective baseHomD := by
    intro gG
    have hgG_mem : gG ∈ Subgroup.closure ((D.S : Set D.G) ∪ (Subgroup.zpowers D.f : Set D.G)) := by
      rw [← Subgroup.sup_eq_closure, D.sup_S_zpowers_f]
      trivial
    apply Subgroup.closure_induction
      (k := (D.S : Set D.G) ∪ (Subgroup.zpowers D.f : Set D.G))
      (p := fun k _ ↦ ∃ φ : subgroupD E D, baseHomD φ = k)
    · rintro k (hkS | hkf)
      · obtain ⟨α, β, hcomp⟩ := exists_compatibleTriple E D ⟨k, hkS⟩
        have hmem : tripleIso E D α β ⟨k, hkS⟩ ∈ subgroupN E D :=
          ⟨α, β, ⟨k, hkS⟩, hcomp, rfl⟩
        let φ : subgroupD E D := ⟨tripleIso E D α β ⟨k, hkS⟩, Subgroup.mem_sup_left hmem⟩
        refine ⟨φ, Subtype.ext (RelIso.ext fun v ↦ ?_)⟩
        rw [← hbaseHomD_spec φ ⟨0, hk0⟩ v]
        rcases mem_Xpart_or_Ypart E D v with ⟨j, hv⟩ | ⟨j, hv⟩
        · exact congrArg Prod.snd (tripleIso_apply_of_mem_Xpart E D α β ⟨k, hkS⟩ hv ⟨0, hk0⟩)
        · exact congrArg Prod.snd (tripleIso_apply_of_mem_Ypart E D α β ⟨k, hkS⟩ hv ⟨0, hk0⟩)
      · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hkf
        let φ : subgroupD E D :=
          ⟨liftGraphIso E.k D.f.1,
            Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩
        have hφ_eq : baseHomD φ = D.f := by
          apply Subtype.ext
          apply RelIso.ext
          intro v
          rw [← hbaseHomD_spec φ ⟨0, hk0⟩ v]
          rfl
        exact ⟨φ ^ m, by rw [map_zpow, hφ_eq]⟩
    · exact ⟨1, map_one baseHomD⟩
    · rintro a b _ _ ⟨φ₁, rfl⟩ ⟨φ₂, rfl⟩
      exact ⟨φ₁ * φ₂, map_mul baseHomD φ₁ φ₂⟩
    · rintro a _ ⟨φ, rfl⟩
      exact ⟨φ⁻¹, map_inv baseHomD φ⟩
    · exact hgG_mem
  have htrans : MulAction.IsPretransitive (subgroupD E D) (Fin E.k × D.V) := by
    refine ⟨fun p q ↦ ?_⟩
    suffices hreach : ∀ r : Fin E.k × D.V, ∃ g : subgroupD E D, g • (⟨0, hk0⟩, w) = r by
      obtain ⟨g₁, hg₁⟩ := hreach p
      obtain ⟨g₂, hg₂⟩ := hreach q
      refine ⟨g₂ * g₁⁻¹, ?_⟩
      rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]
    have hstab_trans : MulAction.IsPretransitive
        (MulAction.stabilizer (subgroupD E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V))
        ((lexGraph E.k D.Γ).neighborSet (⟨0, hk0⟩, w)) := by
      rw [← MulAction.isPretransitive_inducedPermGroup_iff]
      exact (hloc.isPretransitive_iff).mpr inferInstance
    obtain ⟨u₀, hu₀⟩ := hdeg w
    have hbubble_w : ∀ y : Fin E.k, ∃ g : subgroupD E D, g • (⟨0, hk0⟩, w) = (y, w) := by
      have := D.locallyPerm.isPretransitive
      obtain ⟨gE, hgE⟩ := MulAction.exists_smul_eq D.G w u₀
      obtain ⟨h_edge, hh_edge⟩ := hbaseHomD_surj gE
      have hh_snd : (h_edge.1 (⟨0, hk0⟩, w)).2 = u₀ := by
        rw [hbaseHomD_spec, hh_edge]; exact hgE
      let z₀ : Fin E.k := (h_edge.1 (⟨0, hk0⟩, w)).1
      have hh_eq : h_edge.1 (⟨0, hk0⟩, w) = (z₀, u₀) := Prod.ext rfl hh_snd
      have h_inj : Function.Injective (fun y : Fin E.k ↦ (h_edge.1⁻¹ (y, u₀)).1) := by
        intro y₁ y₂ hEq
        have hsnd₁ : (h_edge.1⁻¹ (y₁, u₀)).2 = w := by
          have h1 := hbaseHomD_spec h_edge⁻¹ y₁ u₀
          rw [map_inv, hh_edge] at h1
          have h2 : gE⁻¹.1 u₀ = w := inv_smul_eq_iff.mpr hgE.symm
          exact h1.trans h2
        have hsnd₂ : (h_edge.1⁻¹ (y₂, u₀)).2 = w := by
          have h1 := hbaseHomD_spec h_edge⁻¹ y₂ u₀
          rw [map_inv, hh_edge] at h1
          have h2 : gE⁻¹.1 u₀ = w := inv_smul_eq_iff.mpr hgE.symm
          exact h1.trans h2
        have hpair : h_edge.1⁻¹ (y₁, u₀) = h_edge.1⁻¹ (y₂, u₀) :=
          Prod.ext hEq (hsnd₁.trans hsnd₂.symm)
        exact (Prod.ext_iff.mp ((h_edge.1⁻¹).injective hpair)).1
      have h_surj : Function.Surjective (fun y : Fin E.k ↦ (h_edge.1⁻¹ (y, u₀)).1) :=
        Finite.injective_iff_surjective.mp h_inj
      intro y
      obtain ⟨y', hy'⟩ := h_surj y
      let nbr₁ : (lexGraph E.k D.Γ).neighborSet (⟨0, hk0⟩, w) := ⟨(z₀, u₀), hu₀⟩
      let nbr₂ : (lexGraph E.k D.Γ).neighborSet (⟨0, hk0⟩, w) := ⟨(y', u₀), hu₀⟩
      obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq
        (MulAction.stabilizer (subgroupD E D) ((⟨0, hk0⟩, w) : Fin E.k × D.V)) nbr₁ nbr₂
      have hg₁_val : g₁.1.1 (z₀, u₀) = (y', u₀) := congrArg Subtype.val hg₁
      refine ⟨h_edge⁻¹ * g₁.1 * h_edge, ?_⟩
      change h_edge.1⁻¹ (g₁.1.1 (h_edge.1 (⟨0, hk0⟩, w))) = (y, w)
      rw [hh_eq, hg₁_val]
      have hsnd_fin : (h_edge.1⁻¹ (y', u₀)).2 = w := by
        have h1 := hbaseHomD_spec h_edge⁻¹ y' u₀
        rw [map_inv, hh_edge] at h1
        have h2 : gE⁻¹.1 u₀ = w := inv_smul_eq_iff.mpr hgE.symm
        exact h1.trans h2
      exact Prod.ext hy' hsnd_fin
    intro ⟨y, v⟩
    have := D.locallyPerm.isPretransitive
    obtain ⟨gV, hgV⟩ := MulAction.exists_smul_eq D.G w v
    obtain ⟨φV, hφV⟩ := hbaseHomD_surj gV
    have hφV_snd : (φV.1 (⟨0, hk0⟩, w)).2 = v := by
      rw [hbaseHomD_spec, hφV]; exact hgV
    let x₀ : Fin E.k := (φV.1 (⟨0, hk0⟩, w)).1
    have hφV_eq : φV.1 (⟨0, hk0⟩, w) = (x₀, v) := Prod.ext rfl hφV_snd
    have h_inj : Function.Injective (fun z : Fin E.k ↦ (φV.1 (z, w)).1) := by
      intro z₁ z₂ hEq
      have hsnd₁ : (φV.1 (z₁, w)).2 = v := (hbaseHomD_spec φV z₁ w).trans (hφV ▸ hgV)
      have hsnd₂ : (φV.1 (z₂, w)).2 = v := (hbaseHomD_spec φV z₂ w).trans (hφV ▸ hgV)
      have hpair : φV.1 (z₁, w) = φV.1 (z₂, w) := Prod.ext hEq (hsnd₁.trans hsnd₂.symm)
      exact (Prod.ext_iff.mp (φV.1.injective hpair)).1
    have h_surj : Function.Surjective (fun z : Fin E.k ↦ (φV.1 (z, w)).1) :=
      Finite.injective_iff_surjective.mp h_inj
    obtain ⟨z, hz⟩ := h_surj y
    obtain ⟨gz, hgz⟩ := hbubble_w z
    refine ⟨φV * gz, ?_⟩
    rw [mul_smul, hgz]
    change φV.1 (z, w) = (y, v)
    have hsnd_fin : (φV.1 (z, w)).2 = v := (hbaseHomD_spec φV z w).trans (hφV ▸ hgV)
    exact Prod.ext hz hsnd_fin
  rw [SimpleGraph.isLocallyPerm_iff_exists]
  exact ⟨hconn, htrans, (⟨0, hk0⟩, w), hloc⟩

end PhasesIVandV

end Papers.arxiv_2508_12588
