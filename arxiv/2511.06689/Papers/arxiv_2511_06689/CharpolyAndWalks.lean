module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A combinatorial proof of the
   trace Cayley-Hamilton theorem", arXiv:2511.06689, https://arxiv.org/abs/2511.06689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Papers.arxiv_2511_06689.Defs

/-!
# Characteristic Polynomial Coefficients via Linear Subdigraphs and Matrix-Power Walks

This module connects linear subdigraphs and directed walks on the weighted digraph of a finite
square matrix `A : Matrix V V K` to the determinant, principal minor sums, characteristic
polynomial coefficients, matrix powers, and traces of powers of `A`:

1. **Permutation-Linear-Subdigraph Bridge**: `liftSubtypeCycle` and
   `linearSubdigraphVerticesEquivPerm` identify linear subdigraphs on `V` covering a vertex subset
   `s : Finset V` with permutations of `s`, matching `cycleCount` to `TauCeti.orbitCount` and
   edge-weight products.
2. **Determinant, Principal Minor Sums, and Characteristic Polynomial**:
   `principalMinor_eq_sum_linearSubdigraph`, `det_eq_sum_linearSubdigraph`,
   `principalMinorSum_eq_sum_linearSubdigraph`, and `coeff_charpoly_sub_eq_lsdSignedWeightSum`
   express determinants, order-`i` principal minor sums, and characteristic polynomial coefficients
   in terms of linear subdigraphs (`lsdSignedWeightSum`).
3. **Walk Weights and Traces of Matrix Powers**: `pow_apply_eq_sum_walk_weight` and
   `trace_pow_eq_closedWalkWeightSum` identify `(A ^ k) i j` with the sum of weights of length-`k`
   walks from `i` to `j`, and `(A ^ k).trace` with `closedWalkWeightSum A k`.

## Main declarations

- `liftSubtypeCycle`, `linearSubdigraphVerticesEquivPerm`
- `principalMinor_eq_sum_linearSubdigraph`, `det_eq_sum_linearSubdigraph`,
  `principalMinorSum_eq_sum_linearSubdigraph`, `coeff_charpoly_sub_eq_lsdSignedWeightSum`
- `pow_apply_eq_sum_walk_weight`, `trace_pow_eq_closedWalkWeightSum`
-/

@[expose] public section

open scoped Finset
open PaperLib

namespace Papers.arxiv_2511_06689

/-! ### Permutation-Linear-Subdigraph Bridge -/

/-- Lifting a cyclic permutation along `Equiv.Perm.ofSubtype` preserves `IsCycle`. -/
theorem isCycle_ofSubtype {V : Type*} [DecidableEq V] {s : Finset V} {c : Equiv.Perm s}
    (hc : c.IsCycle) : (Equiv.Perm.ofSubtype c).IsCycle := by
  obtain ⟨x, hx, hsame⟩ := hc
  refine ⟨x.1, fun h ↦ hx (Subtype.ext ?_), fun y hy ↦ ?_⟩
  · simpa [Equiv.Perm.ofSubtype_apply_of_mem c x.2] using h
  · by_cases hys : y ∈ s
    · have hcy : c ⟨y, hys⟩ ≠ ⟨y, hys⟩ := fun h ↦
        hy (by simpa [Equiv.Perm.ofSubtype_apply_of_mem c hys] using congrArg Subtype.val h)
      obtain ⟨m, hm⟩ := hsame hcy
      refine ⟨m, ?_⟩
      rw [← map_zpow (Equiv.Perm.ofSubtype (p := (· ∈ s))), Equiv.Perm.ofSubtype_apply_coe, hm]
    · exact False.elim (hy (Equiv.Perm.ofSubtype_apply_of_not_mem c hys))

/-- Embed a concrete cycle on the subtype `s : Finset V` into `Equiv.Perm.ConcreteCycle V`. -/
def liftSubtypeCycle {V : Type*} [DecidableEq V] (s : Finset V) :
    Equiv.Perm.ConcreteCycle s ↪ Equiv.Perm.ConcreteCycle V where
  toFun
    | .singleton y => .singleton y.1
    | .ofIsCycle c hc => .ofIsCycle (Equiv.Perm.ofSubtype c) (isCycle_ofSubtype hc)
  inj' := by
    rintro (y₁ | ⟨c₁, _⟩) (y₂ | ⟨c₂, _⟩) h
    · exact congrArg Equiv.Perm.ConcreteCycle.singleton (Subtype.ext (by injection h))
    · cases h
    · cases h
    · have hc : Equiv.Perm.ofSubtype c₁ = Equiv.Perm.ofSubtype c₂ := by injection h
      obtain rfl := Equiv.Perm.ofSubtype_injective hc
      rfl

@[simp, grind =]
theorem liftSubtypeCycle_singleton {V : Type*} [DecidableEq V] (s : Finset V) (y : s) :
    liftSubtypeCycle s (.singleton y) = .singleton y.1 := rfl

@[simp, grind =]
theorem liftSubtypeCycle_ofIsCycle {V : Type*} [DecidableEq V] (s : Finset V) (c : Equiv.Perm s)
    (hc : c.IsCycle) :
    liftSubtypeCycle s (.ofIsCycle c hc) =
      .ofIsCycle (Equiv.Perm.ofSubtype c) (isCycle_ofSubtype hc) := rfl

/-- The support of a lifted cycle is the image of its support under `Subtype.val`. -/
theorem support_liftSubtypeCycle {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V)
    (d : Equiv.Perm.ConcreteCycle s) :
    (liftSubtypeCycle s d).support = d.support.map (Function.Embedding.subtype (· ∈ s)) := by
  cases d with
  | singleton y => simp [Equiv.Perm.ConcreteCycle.support_def]
  | ofIsCycle c hc =>
    rw [liftSubtypeCycle_ofIsCycle, Equiv.Perm.ConcreteCycle.support_def,
      Equiv.Perm.ConcreteCycle.support_def]
    ext x
    rw [Finset.mem_map]
    simp only [Equiv.Perm.mem_support, ne_eq, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    by_cases hxs : x ∈ s
    · simp [Equiv.Perm.ofSubtype_apply_of_mem c hxs, hxs, Subtype.ext_iff]
    · simp [Equiv.Perm.ofSubtype_apply_of_not_mem c hxs, hxs]

/-- Inside `s`, the permutation of a lifted cycle agrees with the underlying cycle permutation. -/
theorem toPerm_liftSubtypeCycle_of_mem {V : Type*} [DecidableEq V] (s : Finset V)
    (d : Equiv.Perm.ConcreteCycle s) {x : V} (hx : x ∈ s) :
    (liftSubtypeCycle s d).toPerm x = (d.toPerm ⟨x, hx⟩).1 := by
  cases d with
  | singleton y => simp [Equiv.Perm.ConcreteCycle.toPerm_def]
  | ofIsCycle c hc =>
    rw [liftSubtypeCycle_ofIsCycle, Equiv.Perm.ConcreteCycle.toPerm_def,
      Equiv.Perm.ConcreteCycle.toPerm_def, Equiv.Perm.ofSubtype_apply_of_mem c hx]

private lemma concreteCycle_toPerm_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) {x : V} (hx : x ∈ b.support) : b.toPerm x ∈ b.support := by
  cases b with
  | singleton y =>
    rw [Equiv.Perm.ConcreteCycle.support_def] at hx ⊢
    rw [Equiv.Perm.ConcreteCycle.toPerm_def, Equiv.Perm.one_apply]
    exact hx
  | ofIsCycle c hc =>
    rw [Equiv.Perm.ConcreteCycle.support_def] at hx ⊢
    rw [Equiv.Perm.ConcreteCycle.toPerm_def]
    exact Equiv.Perm.apply_mem_support.mpr hx

/-- The permutation associated to a linear subdigraph preserves its covered vertex set. -/
theorem toPerm_mem_vertices_iff {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (x : V) :
    γ.toPerm x ∈ γ.vertices ↔ x ∈ γ.vertices := by
  constructor
  · intro h
    by_contra hx
    rw [γ.toPerm_eq_self_of_notMem_vertices hx] at h
    exact hx h
  · intro hx
    rw [LinearSubdigraph.vertices_def, Finset.mem_biUnion] at hx ⊢
    obtain ⟨b, hb, hxb⟩ := hx
    refine ⟨b, hb, ?_⟩
    rw [γ.toPerm_apply_mem_support hb hxb]
    exact concreteCycle_toPerm_mem_support b hxb

private lemma exists_liftSubtypeCycle_eq_of_support_subset {V : Type*} [Fintype V] [DecidableEq V]
    {s : Finset V} {b : Equiv.Perm.ConcreteCycle V} (hb : b.support ⊆ s) :
    ∃ d : Equiv.Perm.ConcreteCycle s, liftSubtypeCycle s d = b := by
  cases b with
  | singleton x =>
    have hx : x ∈ s := hb (by simp [Equiv.Perm.ConcreteCycle.support_def])
    exact ⟨.singleton ⟨x, hx⟩, rfl⟩
  | ofIsCycle c hc =>
    rw [Equiv.Perm.ConcreteCycle.support_def] at hb
    have hinv : ∀ x : V, c x ∈ s ↔ x ∈ s := Equiv.Perm.isInvariant_of_support_le hb
    let c' : Equiv.Perm s := c.subtypePerm hinv
    have hc' : c'.IsCycle := by
      obtain ⟨x, hx, hsame⟩ := hc
      have hxs : x ∈ s := hb (Equiv.Perm.mem_support.mpr hx)
      refine ⟨⟨x, hxs⟩, fun h ↦ hx ?_, fun y hy ↦ ?_⟩
      · simpa [c', Equiv.Perm.subtypePerm_apply] using congrArg Subtype.val h
      · have hcy : c y.1 ≠ y.1 := fun h ↦
          hy (Subtype.ext (by simpa [c', Equiv.Perm.subtypePerm_apply] using h))
        exact Equiv.Perm.sameCycle_subtypePerm.mpr (hsame hcy)
    refine ⟨.ofIsCycle c' hc', ?_⟩
    rw [liftSubtypeCycle_ofIsCycle]
    congr 1
    exact Equiv.Perm.ofSubtype_subtypePerm hinv fun x hx ↦ hb (Equiv.Perm.mem_support.mpr hx)

/-- Construct a linear subdigraph covering `s : Finset V` from a permutation of `s`. -/
noncomputable def linearSubdigraphFromPerm {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (σ : Equiv.Perm s) : { γ : LinearSubdigraph V // γ.vertices = s } :=
  let γ : LinearSubdigraph V := ⟨σ.concreteCycles.map (liftSubtypeCycle s), by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.mem_coe, Finset.mem_map] at hb₁ hb₂
    obtain ⟨d₁, hd₁, rfl⟩ := hb₁
    obtain ⟨d₂, hd₂, rfl⟩ := hb₂
    have hdne : d₁ ≠ d₂ := fun h ↦ hne (congrArg (liftSubtypeCycle s) h)
    have hdsj := σ.pairwiseDisjoint_support_concreteCycles hd₁ hd₂ hdne
    change Disjoint (liftSubtypeCycle s d₁).support (liftSubtypeCycle s d₂).support
    rw [support_liftSubtypeCycle, support_liftSubtypeCycle, Finset.disjoint_map]
    exact hdsj⟩
  ⟨γ, by
    ext x
    rw [LinearSubdigraph.vertices_def, LinearSubdigraph.cycles_mk, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, hb, hxb⟩
      rw [Finset.mem_map] at hb
      obtain ⟨d, _, rfl⟩ := hb
      rw [support_liftSubtypeCycle, Finset.mem_map] at hxb
      obtain ⟨y, _, rfl⟩ := hxb
      exact y.2
    · intro hx
      have huniv : (⟨x, hx⟩ : s) ∈ σ.concreteCycles.biUnion Equiv.Perm.ConcreteCycle.support := by
        rw [Equiv.Perm.biUnion_support_concreteCycles]
        exact Finset.mem_univ _
      rw [Finset.mem_biUnion] at huniv
      obtain ⟨d, hd, hyd⟩ := huniv
      refine ⟨liftSubtypeCycle s d, Finset.mem_map_of_mem _ hd, ?_⟩
      rw [support_liftSubtypeCycle]
      exact Finset.mem_map.mpr ⟨⟨x, hx⟩, hyd, rfl⟩⟩

private lemma cycles_linearSubdigraphFromPerm {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (σ : Equiv.Perm s) :
    (linearSubdigraphFromPerm s σ).1.cycles = σ.concreteCycles.map (liftSubtypeCycle s) :=
  LinearSubdigraph.cycles_mk _ _

/-- Bijection between linear subdigraphs on `V` covering exactly `s : Finset V` and permutations
of `s`. -/
noncomputable def linearSubdigraphVerticesEquivPerm {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) : { γ : LinearSubdigraph V // γ.vertices = s } ≃ Equiv.Perm s where
  toFun γ :=
    γ.1.toPerm.subtypePerm fun x ↦ by
      have h : γ.1.toPerm x ∈ γ.1.vertices ↔ x ∈ γ.1.vertices := toPerm_mem_vertices_iff γ.1 x
      rwa [γ.2] at h
  invFun := linearSubdigraphFromPerm s
  left_inv γ := by
    classical
    rcases γ with ⟨γ, hγ⟩
    apply Subtype.ext
    apply LinearSubdigraph.ext
    rw [cycles_linearSubdigraphFromPerm]
    set σ : Equiv.Perm s :=
      γ.toPerm.subtypePerm fun x ↦ by
        have h : γ.toPerm x ∈ γ.vertices ↔ x ∈ γ.vertices := toPerm_mem_vertices_iff γ x
        rwa [hγ] at h
    ext b
    rw [Finset.mem_map]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hb_supp : (liftSubtypeCycle s d).support ⊆ s := by
        intro x hx
        rw [support_liftSubtypeCycle, Finset.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.2
      have hb_perm : liftSubtypeCycle s d ∈ γ.toPerm.concreteCycles := by
        rw [Equiv.Perm.mem_concreteCycles_iff]
        intro x hx
        rw [support_liftSubtypeCycle, Finset.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hdy := congrArg Subtype.val (Equiv.Perm.mem_concreteCycles_iff.mp hd y hy)
        simpa [Equiv.Perm.subtypePerm_apply, toPerm_liftSubtypeCycle_of_mem s d y.2] using hdy
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (liftSubtypeCycle s d).one_le_card_support)
      have hx₀_vert : x₀ ∈ γ.vertices := hγ ▸ hb_supp hx₀
      rw [LinearSubdigraph.vertices_def, Finset.mem_biUnion] at hx₀_vert
      obtain ⟨b', hb', hx₀'⟩ := hx₀_vert
      have hb'_perm : b' ∈ γ.toPerm.concreteCycles :=
        Equiv.Perm.mem_concreteCycles_iff.mpr fun x hx ↦ γ.toPerm_apply_mem_support hb' hx
      by_cases heq : liftSubtypeCycle s d = b'
      · exact heq ▸ hb'
      · exact False.elim (Finset.disjoint_left.mp
          (γ.toPerm.pairwiseDisjoint_support_concreteCycles hb_perm hb'_perm heq) hx₀ hx₀')
    · intro hb
      have hsub : b.support ⊆ s := by
        rw [← hγ, LinearSubdigraph.vertices_def]
        exact Finset.subset_biUnion_of_mem Equiv.Perm.ConcreteCycle.support hb
      obtain ⟨d, hd_eq⟩ := exists_liftSubtypeCycle_eq_of_support_subset hsub
      refine ⟨d, Equiv.Perm.mem_concreteCycles_iff.mpr fun y hy ↦ ?_, hd_eq⟩
      apply Subtype.ext
      have hyb : y.1 ∈ b.support := by
        rw [← hd_eq, support_liftSubtypeCycle, Finset.mem_map]
        exact ⟨y, hy, rfl⟩
      simp only [Equiv.Perm.subtypePerm_apply]
      rw [γ.toPerm_apply_mem_support hb hyb, ← hd_eq, toPerm_liftSubtypeCycle_of_mem s d y.2]
  right_inv σ := by
    classical
    ext y
    simp only [Equiv.Perm.subtypePerm_apply]
    set γ := linearSubdigraphFromPerm s σ
    have hy_univ : y ∈ σ.concreteCycles.biUnion Equiv.Perm.ConcreteCycle.support := by
      rw [Equiv.Perm.biUnion_support_concreteCycles]
      exact Finset.mem_univ y
    rw [Finset.mem_biUnion] at hy_univ
    obtain ⟨d, hd, hyd⟩ := hy_univ
    have hbd : liftSubtypeCycle s d ∈ γ.1.cycles := by
      rw [cycles_linearSubdigraphFromPerm]
      exact Finset.mem_map_of_mem _ hd
    have hyb : y.1 ∈ (liftSubtypeCycle s d).support := by
      rw [support_liftSubtypeCycle, Finset.mem_map]
      exact ⟨y, hyd, rfl⟩
    rw [γ.1.toPerm_apply_mem_support hbd hyb, toPerm_liftSubtypeCycle_of_mem s d y.2,
      ← Equiv.Perm.mem_concreteCycles_iff.mp hd y hyd]

@[simp, grind =]
theorem linearSubdigraphVerticesEquivPerm_apply_coe {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (γ : { γ : LinearSubdigraph V // γ.vertices = s }) (x : s) :
    ((linearSubdigraphVerticesEquivPerm s γ) x).1 = γ.1.toPerm x.1 :=
  rfl

/-- The cycle count of a linear subdigraph covering `s` equals the orbit count of its associated
permutation on `s`. -/
theorem cycleCount_eq_orbitCount_linearSubdigraphVerticesEquivPerm {V : Type*} [Fintype V]
    [DecidableEq V] (s : Finset V) (γ : { γ : LinearSubdigraph V // γ.vertices = s }) :
    γ.1.cycleCount = TauCeti.orbitCount (linearSubdigraphVerticesEquivPerm s γ) := by
  classical
  have hsymm := (linearSubdigraphVerticesEquivPerm s).symm_apply_apply γ
  set σ : Equiv.Perm s := linearSubdigraphVerticesEquivPerm s γ
  have hcyc : γ.1.cycles = σ.concreteCycles.map (liftSubtypeCycle s) := by
    have h := congrArg (fun x : { γ : LinearSubdigraph V // γ.vertices = s } ↦ x.1.cycles) hsymm
    change (linearSubdigraphFromPerm s σ).1.cycles = γ.1.cycles at h
    rw [cycles_linearSubdigraphFromPerm] at h
    exact h.symm
  rw [LinearSubdigraph.cycleCount_def, hcyc, Finset.card_map]
  have hmem : σ ∈ Equiv.Perm.permsWithCycles s (TauCeti.orbitCount σ) := by
    rw [Equiv.Perm.permsWithCycles_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  exact Equiv.Perm.mem_permsWithCycles_iff_card_concreteCycles.mp hmem

/-- The weight of a linear subdigraph covering `s` equals the product of matrix entries along its
associated permutation on `s`. -/
theorem weight_eq_prod_linearSubdigraphVerticesEquivPerm {V K : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring K] (A : Matrix V V K) (s : Finset V)
    (γ : { γ : LinearSubdigraph V // γ.vertices = s }) :
    γ.1.weight A = ∏ x : s, A x.1 ((linearSubdigraphVerticesEquivPerm s γ x).1) := by
  rw [LinearSubdigraph.weight_eq_prod_vertices, γ.2]
  rw [← Finset.prod_coe_sort s (fun x ↦ A x (γ.1.toPerm x))]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [linearSubdigraphVerticesEquivPerm_apply_coe]

/-! ### Determinant, Principal Minor Sums, and Characteristic Polynomial -/

/-- The principal minor of `A` on `s : Finset V` as a sign-weighted sum over linear subdigraphs
covering `s`. -/
theorem principalMinor_eq_sum_linearSubdigraph {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] (A : Matrix V V K) (s : Finset V) :
    A.principalMinor s =
      ∑ γ ∈ Finset.univ.filter (fun γ : LinearSubdigraph V ↦ γ.vertices = s),
        (-1 : K) ^ (#s - γ.cycleCount) * γ.weight A := by
  classical
  rw [Matrix.principalMinor_def, ← Matrix.det_transpose, Matrix.det_apply]
  simp_rw [Matrix.transpose_apply, Matrix.submatrix_apply,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_coe, Units.smul_def,
    zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have heq :
      ∑ σ : Equiv.Perm s, (-1 : K) ^ (#s - TauCeti.orbitCount σ) * ∏ x : s, A x.1 (σ x).1 =
        ∑ γ : { γ : LinearSubdigraph V // γ.vertices = s },
          (-1 : K) ^ (#s - γ.1.cycleCount) * γ.1.weight A := by
    refine Fintype.sum_equiv (linearSubdigraphVerticesEquivPerm s).symm _ _ fun σ ↦ ?_
    set γ := (linearSubdigraphVerticesEquivPerm s).symm σ
    have hσ : linearSubdigraphVerticesEquivPerm s γ = σ :=
      (linearSubdigraphVerticesEquivPerm s).apply_symm_apply σ
    rw [cycleCount_eq_orbitCount_linearSubdigraphVerticesEquivPerm s γ,
      weight_eq_prod_linearSubdigraphVerticesEquivPerm A s γ, hσ]
  rw [heq]
  let T : Finset (LinearSubdigraph V) :=
    Finset.univ.filter (fun γ : LinearSubdigraph V ↦ γ.vertices = s)
  have hsub :
      ∑ γ : { γ : LinearSubdigraph V // γ.vertices = s },
          (-1 : K) ^ (#s - γ.1.cycleCount) * γ.1.weight A =
        ∑ γ : T, (-1 : K) ^ (#s - γ.1.cycleCount) * γ.1.weight A := by
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun γ ↦ ?_) _ _ fun _ ↦ rfl
    simp [T]
  rw [hsub]
  exact Finset.sum_coe_sort T (fun γ ↦ (-1 : K) ^ (#s - γ.cycleCount) * γ.weight A)

/-- Determinant of `A` as a sign-weighted sum over spanning linear subdigraphs. -/
theorem det_eq_sum_linearSubdigraph {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) :
    A.det =
      ∑ γ ∈ Finset.univ.filter (fun γ : LinearSubdigraph V ↦ γ.vertices = Finset.univ),
        (-1 : K) ^ (Fintype.card V - γ.cycleCount) * γ.weight A := by
  rw [← Matrix.principalMinor_univ, principalMinor_eq_sum_linearSubdigraph, Finset.card_univ]

/-- Order-`i` principal minor sum of `A` as a sign-weighted sum over linear subdigraphs of length
`i`. -/
theorem principalMinorSum_eq_sum_linearSubdigraph {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] (A : Matrix V V K) (i : ℕ) :
    A.principalMinorSum i =
      ∑ γ ∈ linearSubdigraphsOfLength V i, (-1 : K) ^ (i - γ.cycleCount) * γ.weight A := by
  classical
  rw [Matrix.principalMinorSum_def]
  have hpm :
      ∑ s ∈ Finset.univ.powersetCard i, A.principalMinor s =
        ∑ s ∈ Finset.univ.powersetCard i,
          ∑ γ ∈ Finset.univ.filter (fun γ : LinearSubdigraph V ↦ γ.vertices = s),
            (-1 : K) ^ (i - γ.cycleCount) * γ.weight A := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [principalMinor_eq_sum_linearSubdigraph, (Finset.mem_powersetCard.mp hs).2]
  have hmaps : ∀ γ ∈ linearSubdigraphsOfLength V i,
      γ.vertices ∈ Finset.univ.powersetCard i := by
    intro γ hγ
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← LinearSubdigraph.length_def]
    exact mem_linearSubdigraphsOfLength_iff.mp hγ
  have hfib :
      ∑ s ∈ Finset.univ.powersetCard i,
          ∑ γ ∈ Finset.univ.filter (fun γ : LinearSubdigraph V ↦ γ.vertices = s),
            (-1 : K) ^ (i - γ.cycleCount) * γ.weight A =
        ∑ s ∈ Finset.univ.powersetCard i,
          ∑ γ ∈ (linearSubdigraphsOfLength V i).filter (fun γ ↦ γ.vertices = s),
            (-1 : K) ^ (i - γ.cycleCount) * γ.weight A := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_linearSubdigraphsOfLength_iff,
      LinearSubdigraph.length_def]
    exact ⟨fun h ↦ ⟨by rw [h, (Finset.mem_powersetCard.mp hs).2], h⟩, fun h ↦ h.2⟩
  rw [hpm, hfib]
  exact Finset.sum_fiberwise_of_maps_to hmaps
    (fun γ ↦ (-1 : K) ^ (i - γ.cycleCount) * γ.weight A)

private lemma cycleCount_le_length {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) : γ.cycleCount ≤ γ.length := by
  rw [LinearSubdigraph.cycleCount_def, LinearSubdigraph.length_eq_sum_cycleLength]
  calc
    #γ.cycles = ∑ _b ∈ γ.cycles, 1 := by simp
    _ ≤ ∑ b ∈ γ.cycles, cycleLength b := Finset.sum_le_sum fun b _ ↦ one_le_cycleLength b

/-- Each characteristic polynomial coefficient of `A` equals the sign-weighted sum
`lsdSignedWeightSum A i` over linear subdigraphs of length `i`. -/
theorem coeff_charpoly_sub_eq_lsdSignedWeightSum {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] (A : Matrix V V K) {i : ℕ} (hi : i ≤ Fintype.card V) :
    A.charpoly.coeff (Fintype.card V - i) = lsdSignedWeightSum A i := by
  rw [Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A hi,
    principalMinorSum_eq_sum_linearSubdigraph, Finset.mul_sum, lsdSignedWeightSum_def]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hle : γ.cycleCount ≤ i :=
    (cycleCount_le_length γ).trans_eq (mem_linearSubdigraphsOfLength_iff.mp hγ)
  have hpow : i + (i - γ.cycleCount) = 2 * (i - γ.cycleCount) + γ.cycleCount := by omega
  rw [← mul_assoc, ← pow_add, hpow, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### Walk Weights and Traces of Matrix Powers -/

/-- The `(i, j)` entry of `A ^ k` equals the sum of weights of all walks of length `k` from `i`
to `j`. -/
theorem pow_apply_eq_sum_walk_weight {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (k : ℕ) (i j : V) :
    (A ^ k) i j =
      ∑ w ∈ Finset.univ.filter (fun w : Walk V k ↦ w.start = i ∧ w.finish = j), w.weight A := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hfilt :
          Finset.univ.filter (fun w : Walk V 0 ↦ w.start = i ∧ w.finish = i) =
            {Walk.mk (fun _ ↦ i)} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, _⟩
          ext t
          rw [Fin.eq_zero t, ← Walk.start_def, hw]
        · rintro rfl
          simp
      rw [hfilt, Finset.sum_singleton, Walk.weight_zero]
      simp
    · have hfilt :
          Finset.univ.filter (fun w : Walk V 0 ↦ w.start = i ∧ w.finish = j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hwi, hwj⟩ := (Finset.mem_filter.mp hw).2
        apply hij
        rw [← hwi, ← hwj, Walk.start_def, Walk.finish_def, Fin.last_zero]
      rw [hfilt, Finset.sum_empty]
      simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hstep :
        ∑ m : V, A i m * (A ^ k) m j =
          ∑ m : V,
            ∑ u ∈ (Finset.univ.filter (fun u : Walk V k ↦ u.finish = j)).filter
              (fun u ↦ u.start = m), A i u.start * u.weight A := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ih m, Finset.mul_sum]
      have hfilt :
          Finset.univ.filter (fun u : Walk V k ↦ u.start = m ∧ u.finish = j) =
            (Finset.univ.filter (fun u : Walk V k ↦ u.finish = j)).filter
              (fun u ↦ u.start = m) := by
        ext u
        simp [and_comm]
      rw [hfilt]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [(Finset.mem_filter.mp hu).2]
    rw [hstep, Finset.sum_fiberwise (Finset.univ.filter (fun u : Walk V k ↦ u.finish = j))
      Walk.start (fun u ↦ A i u.start * u.weight A)]
    refine Finset.sum_bij (fun u _ ↦ Walk.mk (Fin.cons i u.vertices))
      (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun w hw ↦ ?_) (fun u _ ↦ ?_)
    · rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Walk.start_mk, Fin.cons_zero]
      · rw [Walk.finish_mk, ← Fin.succ_last, Fin.cons_succ, ← Walk.finish_def, hu.2]
    · ext t
      have ht := congrArg (fun w : Walk V (k + 1) ↦ w.vertices t.succ) h
      simpa [Fin.cons_succ] using ht
    · obtain ⟨hwi, hwj⟩ := (Finset.mem_filter.mp hw).2
      refine ⟨Walk.mk (fun t ↦ w.vertices t.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ?_⟩
      · rw [Walk.finish_mk, Fin.succ_last, ← Walk.finish_def, hwj]
      · ext t
        induction t using Fin.cases with
        | zero => simp [← Walk.start_def, hwi]
        | succ t => simp
    · have hw : Walk.mk (fun t : Fin (k + 1) ↦
          (Fin.cons i u.vertices : Fin (k + 2) → V) t.succ) = u := by
        ext t
        simp
      rw [Walk.weight_succ, Walk.vertices_mk, Fin.cons_zero, ← Fin.succ_zero_eq_one,
        Fin.cons_succ, Walk.start_def, hw]

/-- The trace of `A ^ k` equals the sum `closedWalkWeightSum A k` of weights of all closed walks
of length `k`. -/
theorem trace_pow_eq_closedWalkWeightSum {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (k : ℕ) :
    (A ^ k).trace = closedWalkWeightSum A k := by
  rw [closedWalkWeightSum_def, Matrix.trace]
  have hdiag :
      ∑ i : V, (A ^ k).diag i =
        ∑ i : V,
          ∑ w ∈ (Finset.univ.filter (fun w : Walk V k ↦ w.start = w.finish)).filter
            (fun w ↦ w.start = i), w.weight A := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, pow_apply_eq_sum_walk_weight]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.trans h₂.symm, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁.symm.trans h₂⟩⟩
  rw [hdiag, Finset.sum_fiberwise (Finset.univ.filter (fun w : Walk V k ↦ w.start = w.finish))
    Walk.start (fun w ↦ w.weight A)]
  refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun c _ ↦ ⟨c.walk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.closed⟩, by
      apply ClosedWalk.ext
      intro t
      rw [ClosedWalk.vertices_mk, ClosedWalk.vertices_def]⟩)
    (fun w _ ↦ (ClosedWalk.weight_mk A w _).symm)

end Papers.arxiv_2511_06689
