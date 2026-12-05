module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   "Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a
   combinatorial proof", arXiv:2511.10319v1, https://arxiv.org/abs/2511.10319v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10319.DegreeTheorem

import Mathlib.Data.ZMod.Basic

/-!
# Concrete `ℤ_p`-Sphere Witnesses and `d = 0` Errata Counterexamples

Constructs genuine non-degenerate finite `ℤ_p`-combinatorial sphere instances (`S^0` at `p = 2`
and `∂Δ^{d+1}` at any prime `p = d + 2`, in particular `∂Δ^2 = S^1` at `p = 3` with odd
dimension `d = 1`), and provides compiling counterexamples on the `0`-dimensional combinatorial
sphere `S^0 = ∂Δ^1` proving why `1 ≤ d` is necessary for the `d`-chain / degree / co-trajectory
claims of arXiv:2511.10319:

- `A1`: a `0`-cycle `v₀` on `S^0` has unequal coefficient magnitudes `|1| ≠ |0|`.
- `A3`: `v₀ + v₁` and `v₀ - v₁` are distinct non-opposite fundamental `0`-chains on `S^0`.
- `A4`: the `0`-cycle `v₀` is not an integer multiple of the fundamental `0`-chain `v₀ + v₁`.
- `A5` / `d4.6`: the `ℤ_2`-equivariant swap acts as `+1` on `v₀ + v₁` and `-1` on `v₀ - v₁`, and
  the constant map sends `v₀ + v₁` to `2 • v₀` (no degree `k ∈ ℤ`).
- `A6`: the constant cone map `S^0.cone → S^0` sends `v₀ + v₁` to `2 • v₀ ≠ 0`.
- `L4.9` / `C4.8`: for `V = ⊥` on `S^0`, there is no co-`V`-trajectory from `{0}` to `{1}`, and
  `⟨v₀⃖^(V), v₁⟩ = 0 ≠ 1`.

## Source correspondence

- `Hopf-trace_JV_.tex`: Section 1 (`d = 0` sphere examples),
  `L4.9` (L875–896), `C4.8` (L900–912), `A1` (L1052–1069), `A3` (L1085–1111),
  `A4` (L1112–1127), `A5` (L1130–1146), `A6` (L1148–1211).
-/

public section

open Finset TauCeti PreAbstractSimplicialComplex

namespace Papers.arxiv_2511_10319

section ConcreteSpheres

/-- Every standard simplex boundary `∂Δ^{d+1}` (`standardSuccSimplexBoundary d`) is a
combinatorial `d`-sphere (`IsFormanSphere`) for all `d : ℕ`. -/
theorem standardSuccSimplexBoundary_isFormanSphere (d : ℕ) :
    IsFormanSphere (AbstractSimplicialComplex.standardSuccSimplexBoundary d) d := by
  let K := AbstractSimplicialComplex.standardSuccSimplexBoundary d
  have hp : K.IsPseudomanifold d :=
    AbstractSimplicialComplex.isPseudomanifold_standardSuccSimplexBoundary d
  have hc : K.IsClosedWeakPseudomanifold d :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_standardSuccSimplexBoundary d
  have hfin : K.faces.Finite := Set.toFinite _
  refine (isFormanSphere_iff_exists_collapsible_deletion hp hc hfin).mpr ?_
  let τ : Finset (Fin (d + 2)) := Finset.univ.erase 0
  have hτK : τ ∈ K := by
    rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
    refine ⟨Finset.card_pos.mp ?_, Finset.erase_ssubset (Finset.mem_univ 0)⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
    omega
  have hpure : K.toPreAbstractSimplicialComplex.IsPure d :=
    (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hp.isWeakPseudomanifold).isPure
  have hτmax : Maximal (· ∈ K) τ := by
    refine ⟨hτK, fun σ hσ hτsub ↦ ?_⟩
    have hcard_τ : τ.card = d + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]; omega
    exact (Finset.eq_of_subset_of_card_le hτsub
      (by rw [hcard_τ]; exact hpure.card_le hσ)).symm.subset
  exact ⟨τ, hτmax, standardSuccSimplexBoundary_deletion_collapsible hτmax⟩

/-- Canonical cyclic `Multiplicative (ZMod (n + 1))`-action on `Fin (n + 1)` via `ZMod.finEquiv`
(defined as a plain `def` rather than a global instance). -/
@[expose, instance_reducible]
def zmodFinMulAction (n : ℕ) :
    MulAction (Multiplicative (ZMod (n + 1))) (Fin (n + 1)) where
  smul g x := (ZMod.finEquiv (n + 1)).symm (Multiplicative.toAdd g + ZMod.finEquiv (n + 1) x)
  one_smul x := by
    change (ZMod.finEquiv (n + 1)).symm (0 + ZMod.finEquiv (n + 1) x) = x
    rw [zero_add, (ZMod.finEquiv (n + 1)).symm_apply_apply]
  mul_smul g₁ g₂ x := by
    change (ZMod.finEquiv (n + 1)).symm
        ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) + ZMod.finEquiv (n + 1) x) =
      (ZMod.finEquiv (n + 1)).symm (Multiplicative.toAdd g₁ + ZMod.finEquiv (n + 1)
        ((ZMod.finEquiv (n + 1)).symm (Multiplicative.toAdd g₂ + ZMod.finEquiv (n + 1) x)))
    rw [(ZMod.finEquiv (n + 1)).apply_symm_apply, add_assoc]

/-- The cyclic `Multiplicative (ZMod (d + 2))`-action on `Fin (d + 2)` acts simplicially on
`standardSuccSimplexBoundary d`. -/
theorem standardSuccSimplexBoundary_isSimplicialAction (d : ℕ) :
    let _ : MulAction (Multiplicative (ZMod (d + 2))) (Fin (d + 2)) := zmodFinMulAction (d + 1);
    (AbstractSimplicialComplex.standardSuccSimplexBoundary d).IsSimplicialAction
      (Multiplicative (ZMod (d + 2))) := by
  let _ : MulAction (Multiplicative (ZMod (d + 2))) (Fin (d + 2)) := zmodFinMulAction (d + 1)
  refine ⟨fun g σ hσ ↦ ?_⟩
  rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff] at hσ ⊢
  refine ⟨hσ.1.map, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩⟩
  have hcard : (σ.map ⟨(g • ·), MulAction.injective g⟩).card = σ.card := Finset.card_map _
  rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
  have hlt := Finset.card_lt_card hσ.2
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  omega

/-- Whenever `d + 2` is prime, the cyclic `Multiplicative (ZMod (d + 2))`-action on
`standardSuccSimplexBoundary d` has trivial simplex stabilizers. -/
theorem standardSuccSimplexBoundary_hasTrivialSimplexStabilizers {d : ℕ}
    (hp : (d + 2).Prime) :
    let _ : MulAction (Multiplicative (ZMod (d + 2))) (Fin (d + 2)) := zmodFinMulAction (d + 1);
    HasTrivialSimplexStabilizers
      (AbstractSimplicialComplex.standardSuccSimplexBoundary d)
      (Multiplicative (ZMod (d + 2))) := by
  let _ : MulAction (Multiplicative (ZMod (d + 2))) (Fin (d + 2)) := zmodFinMulAction (d + 1)
  rw [hasTrivialSimplexStabilizers_def]
  intro g σ hσ hstab
  by_contra hg
  let a : ZMod (d + 2) := Multiplicative.toAdd g
  have ha : a ≠ 0 := fun h ↦ hg h
  have ha_inv : a⁻¹ * a = 1 := by
    have hcop : Nat.Coprime a.val (d + 2) := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (ZMod.val_pos.mpr ha) (ZMod.val_lt a))).symm
    rw [mul_comm, ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]
  obtain ⟨hσne, hσsub⟩ := AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff.mp hσ
  obtain ⟨x₀, hx₀⟩ := hσne
  let e := ZMod.finEquiv (d + 2)
  let z₀ : ZMod (d + 2) := e x₀
  have hstep : ∀ k : ℕ, e.symm (z₀ + (k : ZMod (d + 2)) * a) ∈ σ := by
    intro k
    induction k with
    | zero => simpa [z₀] using hx₀
    | succ k ih =>
      have hgmem : g • e.symm (z₀ + (k : ZMod (d + 2)) * a) ∈ σ := by
        rw [← hstab, Finset.mem_map]
        exact ⟨e.symm (z₀ + (k : ZMod (d + 2)) * a), ih, rfl⟩
      have hsmul : g • e.symm (z₀ + (k : ZMod (d + 2)) * a) =
          e.symm (z₀ + ((k + 1 : ℕ) : ZMod (d + 2)) * a) := by
        change e.symm (a + e (e.symm (z₀ + (k : ZMod (d + 2)) * a))) = _
        rw [e.apply_symm_apply]
        congr 1
        push_cast
        ring
      rwa [hsmul] at hgmem
  have hall : σ = Finset.univ := by
    ext y
    simp only [Finset.mem_univ, iff_true]
    let z : ZMod (d + 2) := e y - z₀
    let k : ℕ := (z * a⁻¹).val
    have hk : z₀ + (k : ZMod (d + 2)) * a = e y := by
      have hk' : (k : ZMod (d + 2)) = z * a⁻¹ := ZMod.natCast_zmod_val (z * a⁻¹)
      rw [hk', mul_assoc, ha_inv, mul_one]
      simp [z]
    simpa [hk] using hstep k
  exact hσsub.ne hall

/-- Whenever `d + 2` is prime, `∂Δ^{d+1}` with the cyclic `ZMod (d + 2)`-action is a
`ℤ_{d+2}`-combinatorial `d`-sphere. -/
theorem standardSuccSimplexBoundary_isZpCombinatorialSphere {d : ℕ} (hp : (d + 2).Prime) :
    let _ : MulAction (Multiplicative (ZMod (d + 2))) (Fin (d + 2)) := zmodFinMulAction (d + 1);
    IsZpCombinatorialSphere (d + 2)
      (AbstractSimplicialComplex.standardSuccSimplexBoundary d) d := by
  intro _
  rw [isZpCombinatorialSphere_iff]
  exact ⟨hp, standardSuccSimplexBoundary_isSimplicialAction d,
    standardSuccSimplexBoundary_hasTrivialSimplexStabilizers hp,
    standardSuccSimplexBoundary_isFormanSphere d⟩

/-- Concrete `ℤ_2`-combinatorial `0`-sphere `S^0 = ∂Δ^1` (`Fin 2`). -/
theorem s0Sphere_isZpCombinatorialSphere :
    let _ : MulAction (Multiplicative (ZMod 2)) (Fin 2) := zmodFinMulAction 1;
    IsZpCombinatorialSphere 2 (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 0 :=
  standardSuccSimplexBoundary_isZpCombinatorialSphere (d := 0) (by decide)

/-- Concrete `ℤ_3`-combinatorial `1`-sphere `S^1 = ∂Δ^2` (`Fin 3`, odd dimension `d = 1`). -/
theorem s1Sphere_isZpCombinatorialSphere :
    let _ : MulAction (Multiplicative (ZMod 3)) (Fin 3) := zmodFinMulAction 2;
    IsZpCombinatorialSphere 3 (AbstractSimplicialComplex.standardSuccSimplexBoundary 1) 1 :=
  standardSuccSimplexBoundary_isZpCombinatorialSphere (d := 1) (by decide)

end ConcreteSpheres

section DimZeroCounterexamples

private def s0Cell0 :
    (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).RealizationCell 0 :=
  AbstractSimplicialComplex.RealizationCell.vertex
    (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 0

private def s0Cell1 :
    (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).RealizationCell 0 :=
  AbstractSimplicialComplex.RealizationCell.vertex
    (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 1

private theorem s0Cell0_ne_s0Cell1 : s0Cell0 ≠ s0Cell1 := by
  intro h
  have hv := congrArg
    (fun c : (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).RealizationCell 0 ↦ c.1.1)
    h
  dsimp only [s0Cell0, s0Cell1] at hv
  rw [AbstractSimplicialComplex.RealizationCell.vertex_val,
    AbstractSimplicialComplex.RealizationCell.vertex_val] at hv
  have hmem : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := hv ▸ Finset.mem_singleton_self 0
  simp at hmem

private theorem s0Cell_eq_zero_or_one
    (σ : (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).RealizationCell 0) :
    σ = s0Cell0 ∨ σ = s0Cell1 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp σ.2
  fin_cases x
  · exact Or.inl (AbstractSimplicialComplex.RealizationCell.ext
      (hx.trans (AbstractSimplicialComplex.RealizationCell.vertex_val
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 0).symm))
  · exact Or.inr (AbstractSimplicialComplex.RealizationCell.ext
      (hx.trans (AbstractSimplicialComplex.RealizationCell.vertex_val
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 1).symm))

private theorem s0Complex_isFundamentalChain_zero
    {c : OrderedSimplicialChain (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) ℤ 0}
    (hc0 : c s0Cell0 = 1 ∨ c s0Cell0 = -1) (hc1 : c s0Cell1 = 1 ∨ c s0Cell1 = -1) :
    (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).IsFundamentalChain 0 c := by
  rw [AbstractSimplicialComplex.isFundamentalChain_iff]
  refine ⟨fun σ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · rcases s0Cell_eq_zero_or_one σ with rfl | rfl <;> assumption
  · rw [AbstractSimplicialComplex.isInteriorRidge_iff,
      PreAbstractSimplicialComplex.isInteriorRidge_iff] at hρ
    exact absurd hρ.1
      ((AbstractSimplicialComplex.standardSuccSimplexBoundary
        0).toPreAbstractSimplicialComplex.not_isRidge_zero ρ.1.1)

private def s0SwapMap :
    SimplicialMap
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).toPreAbstractSimplicialComplex
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).toPreAbstractSimplicialComplex
    where
  toFun x := x + 1
  map_face' σ hσ := by
    change σ ∈ AbstractSimplicialComplex.standardSuccSimplexBoundary 0 at hσ
    change σ.image (fun x ↦ x + 1) ∈ AbstractSimplicialComplex.standardSuccSimplexBoundary 0
    rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff] at hσ ⊢
    refine ⟨hσ.1.image _, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩⟩
    have hcard : (σ.image (· + (1 : Fin 2))).card ≤ σ.card := Finset.card_image_le
    rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
    have hlt := Finset.card_lt_card hσ.2
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    omega

private def s0ConstZeroConeMap :
    SimplicialMap
      (AbstractSimplicialComplex.standardSuccSimplexBoundary
        0).cone.toPreAbstractSimplicialComplex
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).toPreAbstractSimplicialComplex
    where
  toFun _ := 0
  map_face' σ hσ := by
    have hne : σ.Nonempty :=
      ((AbstractSimplicialComplex.standardSuccSimplexBoundary 0).cone.isRelLowerSet_faces hσ).1
    rw [Finset.image_const hne]
    exact (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).singleton_mem 0

private def s0ConstZeroMap :
    SimplicialMap
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).toPreAbstractSimplicialComplex
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).toPreAbstractSimplicialComplex
    where
  toFun _ := 0
  map_face' σ hσ := by
    have hne : σ.Nonempty :=
      ((AbstractSimplicialComplex.standardSuccSimplexBoundary 0).isRelLowerSet_faces hσ).1
    rw [Finset.image_const hne]
    exact (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).singleton_mem 0

private theorem map_s0Cell {L : AbstractSimplicialComplex (Fin 2)}
    (f : SimplicialMap
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (a : Fin 2) :
    OrderedSimplicialChain.map ℤ f 0
        (Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex
          (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) a) 1) =
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex L (f a)) 1 := by
  rw [OrderedSimplicialChain.map_single, one_smul]
  have heq : f ∘ (AbstractSimplicialComplex.RealizationCell.vertex
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) a).vertexEmbedding =
      (AbstractSimplicialComplex.RealizationCell.vertex L (f a)).vertexEmbedding := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp [AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex]
  rw [heq, OrderedSimplicialChain.tupleChain_vertexEmbedding]

/-- **Erratum (`A1` at `d = 0`)**: on the `0`-dimensional combinatorial sphere `S^0`, a `0`-cycle
`β` need not satisfy `|β σ₁| = |β σ₂|`: `β = s0Cell0` is a `0`-cycle with `|1| ≠ |0|`. -/
theorem errata_A1_fails_dim_zero :
    ∃ (c : OrderedSimplicialChain
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) ℤ 0)
      (σ₁ σ₂ : (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).RealizationCell 0),
      IsFormanSphere (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 0 ∧
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).outBoundary ℤ 0 c = 0 ∧
      |c σ₁| ≠ |c σ₂| := by
  refine ⟨Finsupp.single s0Cell0 1, s0Cell0, s0Cell1,
    standardSuccSimplexBoundary_isFormanSphere 0, ?_, ?_⟩
  · rw [AbstractSimplicialComplex.outBoundary_zero, LinearMap.zero_apply]
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne s0Cell0_ne_s0Cell1.symm]
    decide

/-- **Erratum (`A3` at `d = 0`)**: on `S^0`, `c₊ = v₀ + v₁` and `c₋ = v₀ - v₁` are both integral
fundamental `0`-chains with `c₊ ≠ c₋` and `c₊ ≠ -c₋`. -/
theorem errata_A3_fails_dim_zero :
    ∃ (c₁ c₂ : OrderedSimplicialChain
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) ℤ 0),
      IsFormanSphere (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 0 ∧
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).IsFundamentalChain 0 c₁ ∧
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).IsFundamentalChain 0 c₂ ∧
      c₁ ≠ c₂ ∧ c₁ ≠ -c₂ := by
  let S0 := AbstractSimplicialComplex.standardSuccSimplexBoundary 0
  let c₁ : OrderedSimplicialChain S0 ℤ 0 := Finsupp.single s0Cell0 1 + Finsupp.single s0Cell1 1
  let c₂ : OrderedSimplicialChain S0 ℤ 0 := Finsupp.single s0Cell0 1 - Finsupp.single s0Cell1 1
  have hne : s0Cell0 ≠ s0Cell1 := s0Cell0_ne_s0Cell1
  refine ⟨c₁, c₂, standardSuccSimplexBoundary_isFormanSphere 0, ?_, ?_, ?_, ?_⟩
  · exact s0Complex_isFundamentalChain_zero
      (Or.inl (by simp [c₁, hne])) (Or.inl (by simp [c₁, hne.symm]))
  · exact s0Complex_isFundamentalChain_zero
      (Or.inl (by simp [c₂, hne])) (Or.inr (by simp [c₂, hne.symm]))
  · intro h
    have hv := congrArg (fun f : OrderedSimplicialChain S0 ℤ 0 ↦ f s0Cell1) h
    simp [c₁, c₂, hne.symm] at hv
  · intro h
    have hv := congrArg (fun f : OrderedSimplicialChain S0 ℤ 0 ↦ f s0Cell0) h
    simp [c₁, c₂, hne] at hv

/-- **Erratum (`A4` at `d = 0`)**: on `S^0`, the `0`-cycle `v₀` is not an integer scalar multiple of
the fundamental `0`-chain `v₀ + v₁`. -/
theorem errata_A4_fails_dim_zero :
    ∃ (c z : OrderedSimplicialChain
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) ℤ 0),
      IsFormanSphere (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 0 ∧
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).IsFundamentalChain 0 c ∧
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).outBoundary ℤ 0 z = 0 ∧
      ∀ k : ℤ, z ≠ k • c := by
  let S0 := AbstractSimplicialComplex.standardSuccSimplexBoundary 0
  let c : OrderedSimplicialChain S0 ℤ 0 := Finsupp.single s0Cell0 1 + Finsupp.single s0Cell1 1
  let z : OrderedSimplicialChain S0 ℤ 0 := Finsupp.single s0Cell0 1
  have hne : s0Cell0 ≠ s0Cell1 := s0Cell0_ne_s0Cell1
  refine ⟨c, z, standardSuccSimplexBoundary_isFormanSphere 0,
    s0Complex_isFundamentalChain_zero
      (Or.inl (by simp [c, hne])) (Or.inl (by simp [c, hne.symm])),
    by rw [AbstractSimplicialComplex.outBoundary_zero, LinearMap.zero_apply], fun k hk ↦ ?_⟩
  have h0 := congrArg (fun f : OrderedSimplicialChain S0 ℤ 0 ↦ f s0Cell0) hk
  have h1 := congrArg (fun f : OrderedSimplicialChain S0 ℤ 0 ↦ f s0Cell1) hk
  simp only [c, z, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, add_zero,
    zero_add, mul_one] at h0 h1
  omega

/-- **Erratum (`A5` / `d4.6` at `d = 0`, equivariant swap)**: on the `ℤ_2`-combinatorial `0`-sphere
`S^0`, the `ℤ_2`-equivariant simplicial swap `v₀ ↔ v₁` acts as `1` on the fundamental `0`-chain
`v₀ + v₁` and as `-1` on the fundamental `0`-chain `v₀ - v₁`. -/
theorem errata_A5_swap_fails_dim_zero :
    let _ : MulAction (Multiplicative (ZMod 2)) (Fin 2) := zmodFinMulAction 1;
    ∃ (f : SimplicialMap
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).toPreAbstractSimplicialComplex
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).toPreAbstractSimplicialComplex)
      (c₁ c₂ : OrderedSimplicialChain
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) ℤ 0)
      (k₁ k₂ : ℤ),
      IsZpCombinatorialSphere 2 (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 0 ∧
      IsEquivariantSimplicialMap f (Multiplicative (ZMod 2)) ∧
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).IsFundamentalChain 0 c₁ ∧
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).IsFundamentalChain 0 c₂ ∧
      OrderedSimplicialChain.map ℤ f 0 c₁ = k₁ • c₁ ∧
      OrderedSimplicialChain.map ℤ f 0 c₂ = k₂ • c₂ ∧
      k₁ ≠ k₂ := by
  let _ : MulAction (Multiplicative (ZMod 2)) (Fin 2) := zmodFinMulAction 1
  let S0 := AbstractSimplicialComplex.standardSuccSimplexBoundary 0
  let c₁ : OrderedSimplicialChain S0 ℤ 0 := Finsupp.single s0Cell0 1 + Finsupp.single s0Cell1 1
  let c₂ : OrderedSimplicialChain S0 ℤ 0 := Finsupp.single s0Cell0 1 - Finsupp.single s0Cell1 1
  have hne : s0Cell0 ≠ s0Cell1 := s0Cell0_ne_s0Cell1
  have hswap0 : s0SwapMap 0 = 1 := rfl
  have hswap1 : s0SwapMap 1 = 0 := rfl
  have hmap0 : OrderedSimplicialChain.map ℤ s0SwapMap 0 (Finsupp.single s0Cell0 1) =
      Finsupp.single s0Cell1 1 := by
    have hm := map_s0Cell s0SwapMap 0
    rw [hswap0] at hm
    exact hm
  have hmap1 : OrderedSimplicialChain.map ℤ s0SwapMap 0 (Finsupp.single s0Cell1 1) =
      Finsupp.single s0Cell0 1 := by
    have hm := map_s0Cell s0SwapMap 1
    rw [hswap1] at hm
    exact hm
  refine ⟨s0SwapMap, c₁, c₂, 1, -1, s0Sphere_isZpCombinatorialSphere, ?_,
    s0Complex_isFundamentalChain_zero
      (Or.inl (by simp [c₁, hne])) (Or.inl (by simp [c₁, hne.symm])),
    s0Complex_isFundamentalChain_zero
      (Or.inl (by simp [c₂, hne])) (Or.inr (by simp [c₂, hne.symm])),
    ?_, ?_, by decide⟩
  · rw [isEquivariantSimplicialMap_iff]
    intro g v
    apply (ZMod.finEquiv 2).injective
    change (ZMod.finEquiv 2)
        ((ZMod.finEquiv 2).symm (Multiplicative.toAdd g + ZMod.finEquiv 2 v) + 1) =
      (ZMod.finEquiv 2)
        ((ZMod.finEquiv 2).symm (Multiplicative.toAdd g + ZMod.finEquiv 2 (v + 1)))
    rw [map_add, (ZMod.finEquiv 2).apply_symm_apply, (ZMod.finEquiv 2).apply_symm_apply,
      map_add, add_assoc]
  · change OrderedSimplicialChain.map ℤ s0SwapMap 0
      (Finsupp.single s0Cell0 1 + Finsupp.single s0Cell1 1) = _
    rw [map_add, hmap0, hmap1, one_smul]
    exact add_comm _ _
  · change OrderedSimplicialChain.map ℤ s0SwapMap 0
      (Finsupp.single s0Cell0 1 - Finsupp.single s0Cell1 1) = _
    rw [map_sub, hmap0, hmap1, neg_one_smul, neg_sub]

/-- **Erratum (`A6` and `d4.6` at `d = 0`, constant cone map)**: the constant cone map
`ψ : S^0.cone → S^0` sends the fundamental `0`-chain `v₀ + v₁` of `S^0` to `2 • v₀ ≠ 0`, which is
also not an integer multiple of `v₀ + v₁`. -/
theorem errata_A6_cone_fails_dim_zero :
    ∃ (ψ : SimplicialMap
        (AbstractSimplicialComplex.standardSuccSimplexBoundary
          0).cone.toPreAbstractSimplicialComplex
        (AbstractSimplicialComplex.standardSuccSimplexBoundary
          0).toPreAbstractSimplicialComplex)
      (c : OrderedSimplicialChain
        (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) ℤ 0),
      IsFormanSphere (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 0 ∧
      (∀ τ ∈ AbstractSimplicialComplex.standardSuccSimplexBoundary 0, τ.card ≤ 0 + 1) ∧
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).IsFundamentalChain 0 c ∧
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).outBoundary ℤ 0 c = 0 ∧
      OrderedSimplicialChain.map ℤ
        (ψ.comp (coneInlMap (AbstractSimplicialComplex.standardSuccSimplexBoundary 0))) 0 c ≠ 0 ∧
      ∀ k : ℤ,
        OrderedSimplicialChain.map ℤ
          (ψ.comp (coneInlMap (AbstractSimplicialComplex.standardSuccSimplexBoundary 0))) 0 c ≠
          k • c := by
  classical
  let S0 := AbstractSimplicialComplex.standardSuccSimplexBoundary 0
  let c : OrderedSimplicialChain S0 ℤ 0 := Finsupp.single s0Cell0 1 + Finsupp.single s0Cell1 1
  have hne : s0Cell0 ≠ s0Cell1 := s0Cell0_ne_s0Cell1
  have hS := standardSuccSimplexBoundary_isFormanSphere 0
  have hcomp_eq : s0ConstZeroConeMap.comp (coneInlMap S0) = s0ConstZeroMap := by
    apply DFunLike.ext; intro x
    rw [SimplicialMap.coe_comp, Function.comp_apply, coneInlMap_apply]
    rfl
  have hmap0 : OrderedSimplicialChain.map ℤ s0ConstZeroMap 0 (Finsupp.single s0Cell0 1) =
      Finsupp.single s0Cell0 1 :=
    map_s0Cell s0ConstZeroMap 0
  have hmap1 : OrderedSimplicialChain.map ℤ s0ConstZeroMap 0 (Finsupp.single s0Cell1 1) =
      Finsupp.single s0Cell0 1 :=
    map_s0Cell s0ConstZeroMap 1
  have himg : OrderedSimplicialChain.map ℤ (s0ConstZeroConeMap.comp (coneInlMap S0)) 0 c =
      (2 : ℤ) • Finsupp.single s0Cell0 1 := by
    rw [hcomp_eq]
    change OrderedSimplicialChain.map ℤ s0ConstZeroMap 0
      (Finsupp.single s0Cell0 1 + Finsupp.single s0Cell1 1) = _
    rw [map_add, hmap0, hmap1, two_smul]
  refine ⟨s0ConstZeroConeMap, c, hS, fun τ hτ ↦ hS.isPure.card_le hτ,
    s0Complex_isFundamentalChain_zero
      (Or.inl (by simp [c, hne])) (Or.inl (by simp [c, hne.symm])),
    by rw [AbstractSimplicialComplex.outBoundary_zero, LinearMap.zero_apply], ?_, ?_⟩
  · change OrderedSimplicialChain.map ℤ (s0ConstZeroConeMap.comp (coneInlMap S0)) 0 c ≠ 0
    rw [himg]
    intro h0
    have hv := congrArg (fun f : OrderedSimplicialChain S0 ℤ 0 ↦ f s0Cell0) h0
    simp at hv
  · intro k hk
    change OrderedSimplicialChain.map ℤ (s0ConstZeroConeMap.comp (coneInlMap S0)) 0 c = k • c at hk
    rw [himg] at hk
    have h0 := congrArg (fun f : OrderedSimplicialChain S0 ℤ 0 ↦ f s0Cell0) hk
    have h1 := congrArg (fun f : OrderedSimplicialChain S0 ℤ 0 ↦ f s0Cell1) hk
    simp only [c, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, add_zero,
      zero_add, mul_one] at h0 h1
    omega

/-- **Erratum (`L4.9` and `C4.8` at `d = 0`)**: on `S^0` with the empty gradient field `V = ⊥`,
`{0}` and `{1}` are the unique `0`-dimensional critical simplices, yet no co-`V`-trajectory runs
from `{0}` to `{1}`, and `⟨{0}⃖^(V), {1}⟩ = 0 ≠ 1`. -/
theorem errata_L49_C48_fails_dim_zero :
    ∃ (V : (AbstractSimplicialComplex.standardSuccSimplexBoundary
        0).toPreAbstractSimplicialComplex.FormanVectorField)
      (hgrad : V.IsGradient)
      (hfin : (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).faces.Finite)
      (v τ : Finset (Fin 2))
      (u : (AbstractSimplicialComplex.standardSuccSimplexBoundary 0).RealizationCell 0),
      IsFormanSphere (AbstractSimplicialComplex.standardSuccSimplexBoundary 0) 0 ∧
      v.card = 1 ∧ τ.card = 0 + 1 ∧ v ≠ τ ∧
      (∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ) ∧
      (¬ ∃ Q : V.CoVTrajectory 0, Q.init = v ∧ Q.term = u.1.1) ∧
      FormanVectorField.innerProd ℤ
        (V.coCriticalChain hgrad hfin ℤ 0 v) (Finsupp.single u 1) ≠ 1 := by
  let S0 := AbstractSimplicialComplex.standardSuccSimplexBoundary 0
  let V : S0.toPreAbstractSimplicialComplex.FormanVectorField := ⊥
  have hgrad : V.IsGradient :=
    fun {_} P hpos _ ↦ absurd (P.paired ⟨0, hpos⟩) (Set.notMem_empty _)
  have hfin : S0.faces.Finite := Set.toFinite _
  have hne_vτ : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hcrit : ∀ σ, V.IsCritical σ ↔ σ = ({0} : Finset (Fin 2)) ∨ σ = {1} := by
    intro σ
    rw [FormanVectorField.isCritical_def]
    simp only [FormanVectorField.bot_pairs, V, Set.notMem_empty, IsEmpty.forall_iff,
      implies_true, or_false, and_true]
    change σ ∈ S0 ↔ _
    rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
    constructor
    · rintro ⟨hσne, hσsub⟩
      have hc : σ.card = 1 := by
        have hlt := Finset.card_lt_card hσsub
        have hpos := Finset.card_pos.mpr hσne
        rw [Finset.card_univ, Fintype.card_fin] at hlt
        omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      fin_cases x <;> simp
    · rintro (rfl | rfl)
      · exact ⟨Finset.singleton_nonempty 0, by decide⟩
      · exact ⟨Finset.singleton_nonempty 1, by decide⟩
  refine ⟨V, hgrad, hfin, {0}, {1}, s0Cell1,
    standardSuccSimplexBoundary_isFormanSphere 0,
    Finset.card_singleton 0, Finset.card_singleton 1, hne_vτ, hcrit, ?_, ?_⟩
  · rintro ⟨Q, hi, ht⟩
    rcases Nat.eq_zero_or_pos Q.len with h0 | hpos
    · have heq := (FormanVectorField.CoVTrajectory.init_eq_term_of_len_zero h0).symm.trans hi
      have hv1 : s0Cell1.1.1 = {1} :=
        AbstractSimplicialComplex.RealizationCell.vertex_val S0 1
      rw [ht, hv1] at heq
      exact hne_vτ.symm heq
    · exact absurd (Q.paired ⟨0, hpos⟩) (Set.notMem_empty _)
  · rw [FormanVectorField.innerProd_single_right, mul_one]
    have hnsupp : s0Cell1 ∉ (V.coCriticalChain hgrad hfin ℤ 0 {0}).support := by
      intro hc
      rcases FormanVectorField.coCriticalChain_support_subset hgrad hfin ℤ hc with h0 | hup
      · have hv1 : s0Cell1.1.1 = {1} :=
          AbstractSimplicialComplex.RealizationCell.vertex_val S0 1
        rw [hv1] at h0
        exact hne_vτ.symm h0
      · obtain ⟨_, hpair⟩ := hup.2
        exact absurd hpair (Set.notMem_empty _)
    rw [Finsupp.notMem_support_iff.mp hnsupp]
    decide

end DimZeroCounterexamples

end Papers.arxiv_2511_10319
