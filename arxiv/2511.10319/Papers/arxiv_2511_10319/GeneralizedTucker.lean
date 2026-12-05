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

public import Papers.arxiv_2511_10319.JoinSpheres
public import Papers.arxiv_2511_10319.WitnessesAndErrata

import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Extension.Linear

/-!
# Generalized `ℤ_p`-Tucker's Lemma and Its Combinatorial Degree Version

Formalizes Theorems `t1.9` and `t1.8` of arXiv:2511.10319 over `ℤ`, together with joint
non-vacuity witnesses for `t1.7`, `l4.9`, `t1.9`, and the sphere/action hypotheses of `t1.8`:

- `t1.9` (`multiJoin_combinatorialDegree_equivariant_modEq`): for any finite family of
  `ℤ_p`-combinatorial spheres `S_0, …, S_n` of total join dimension `∑ i, d i + n ≥ 1`, any
  `ℤ_p`-equivariant simplicial map `f : Bd^k(S_0 * ⋯ * S_n) → S_0 * ⋯ * S_n` satisfies
  `deg(f) ≡ 1 (mod p)` (derived from `multiJoin_isZpCombinatorialSphere` and `t1.7`). Automatic
  sufficient conditions `1 ≤ n` or `2 < p` are packaged via `one_le_multiJoin_dim_of_two_lt_prime`
  and `multiJoin_combinatorialDegree_equivariant_modEq_of_one_le_or_two_lt_prime`.
- `t1.8` (`generalized_zp_tucker`, `generalized_zp_tucker_not_isEquivariant`): generalized
  `ℤ_p`-Tucker's lemma — unconditionally for all `n : ℕ`, dimensions `d`, primes `p`, and
  subdivisions `k : ℕ`, there is no simplicial map `ψ : Bd^k(S_0 * ⋯ * S_n).cone → S_0 * ⋯ * S_n`
  whose restriction to `Bd^k(S_0 * ⋯ * S_n)` is `ℤ_p`-equivariant. When `1 ≤ ∑ i, d i + n`
  this follows from `A6` (`combinatorialDegree_eq_zero_of_cone`) and `t1.9`; when
  `∑ i, d i + n = 0` (`n = 0`, `d 0 = 0`) the cone forces a `ℤ_p`-fixed vertex in `Bd^k(S_0)`
  under the image of `ψ`, contradicting `HasTrivialSimplexStabilizers`.

## Source correspondence

- `Hopf-trace_JV_.tex`: `t1.8` (L161–165, L1215–1227),
  `t1.9` (L169–173, L1040–1042).
-/

public section

open Finset TauCeti PreAbstractSimplicialComplex

namespace Papers.arxiv_2511_10319

section GeneralizedTucker

/-- Whenever `2 < p`, every factor of a family of `ℤ_p`-combinatorial spheres `S_i`
(`i : Fin (n + 1)`) has odd dimension (`l4.9`), so the iterated join dimension satisfies
`1 ≤ ∑ i, d i + n`. -/
theorem one_le_multiJoin_dim_of_two_lt_prime {p : ℕ} (hp2 : 2 < p) {n : ℕ}
    {ι : Fin (n + 1) → Type*}
    {S : ∀ i, AbstractSimplicialComplex (ι i)} {d : Fin (n + 1) → ℕ}
    (hact : ∀ i, MulAction (Multiplicative (ZMod p)) (ι i))
    (hZp : ∀ i, @IsZpCombinatorialSphere (ι i) p (S i) (d i) (hact i)) :
    1 ≤ ∑ i, d i + n := by
  let _ := hact 0
  have hodd : Odd (d 0) := odd_dim_of_isZpCombinatorialSphere (hZp 0) hp2
  have hd0 : 1 ≤ d 0 := hodd.pos
  have hle : d 0 ≤ ∑ i, d i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  omega

/-- **Theorem (`t1.9`)**: combinatorial degree version of the generalized `ℤ_p`-Tucker's lemma.
For any finite family of `ℤ_p`-combinatorial spheres `S_i` (`i : Fin (n + 1)`) of dimensions `d_i`
whose iterated join `multiJoin S` has dimension `∑ i, d i + n ≥ 1`, any `ℤ_p`-equivariant
simplicial map `f : Bd^k(multiJoin S) → multiJoin S` satisfies `deg(f) ≡ 1 [ZMOD p]`. -/
theorem multiJoin_combinatorialDegree_equivariant_modEq {p : ℕ} {n : ℕ}
    {ι : Fin (n + 1) → Type*} [hlin : ∀ i, LinearOrder (ι i)]
    {S : ∀ i, AbstractSimplicialComplex (ι i)} {d : Fin (n + 1) → ℕ}
    (hact : ∀ i, MulAction (Multiplicative (ZMod p)) (ι i))
    (hZp : ∀ i, @IsZpCombinatorialSphere (ι i) p (S i) (d i) (hact i))
    (hd : 1 ≤ ∑ i, d i + n) (k : ℕ) :
    let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder hlin;
    let _ : MulAction (Multiplicative (ZMod p)) (multiJoinVertex ι) :=
      multiJoinMulAction (Multiplicative (ZMod p)) hact;
    have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod p)) :=
      multiJoin_isSimplicialAction (Multiplicative (ZMod p)) hact
        (fun i ↦ (isZpCombinatorialSphere_iff.mp (hZp i)).2.1);
    let _ : MulAction (Multiplicative (ZMod p))
        (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) (multiJoin S) k) :=
      AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod p)) k;
    ∀ f : SimplicialMap
        (AbstractSimplicialComplex.iterBd (multiJoin S) k).toPreAbstractSimplicialComplex
        (multiJoin S).toPreAbstractSimplicialComplex,
      IsEquivariantSimplicialMap f (Multiplicative (ZMod p)) →
      combinatorialDegree hd
        (isZpCombinatorialSphere_iff.mp (multiJoin_isZpCombinatorialSphere p hact hZp)).2.2.2
        k f ≡ 1 [ZMOD p] := by
  intro _ _ _ _ f hf
  exact combinatorialDegree_equivariant_modEq hd
    (multiJoin_isZpCombinatorialSphere p hact hZp) k f hf

/-- **Theorem (`t1.9`, automatic positive-dimension cases)**: whenever either `1 ≤ n` (at least
two spheres in the join) or `2 < p` (odd prime), `1 ≤ ∑ i, d i + n` holds automatically and
`deg(f) ≡ 1 [ZMOD p]`. -/
theorem multiJoin_combinatorialDegree_equivariant_modEq_of_one_le_or_two_lt_prime {p : ℕ} {n : ℕ}
    {ι : Fin (n + 1) → Type*} [hlin : ∀ i, LinearOrder (ι i)]
    {S : ∀ i, AbstractSimplicialComplex (ι i)} {d : Fin (n + 1) → ℕ}
    (hact : ∀ i, MulAction (Multiplicative (ZMod p)) (ι i))
    (hZp : ∀ i, @IsZpCombinatorialSphere (ι i) p (S i) (d i) (hact i))
    (hpos : 1 ≤ n ∨ 2 < p) (k : ℕ) :
    let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder hlin;
    let _ : MulAction (Multiplicative (ZMod p)) (multiJoinVertex ι) :=
      multiJoinMulAction (Multiplicative (ZMod p)) hact;
    have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod p)) :=
      multiJoin_isSimplicialAction (Multiplicative (ZMod p)) hact
        (fun i ↦ (isZpCombinatorialSphere_iff.mp (hZp i)).2.1);
    let _ : MulAction (Multiplicative (ZMod p))
        (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) (multiJoin S) k) :=
      AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod p)) k;
    ∀ f : SimplicialMap
        (AbstractSimplicialComplex.iterBd (multiJoin S) k).toPreAbstractSimplicialComplex
        (multiJoin S).toPreAbstractSimplicialComplex,
      IsEquivariantSimplicialMap f (Multiplicative (ZMod p)) →
      combinatorialDegree
        (hpos.elim (fun hn ↦ by omega) (fun hp2 ↦
          one_le_multiJoin_dim_of_two_lt_prime hp2 hact hZp))
        (isZpCombinatorialSphere_iff.mp (multiJoin_isZpCombinatorialSphere p hact hZp)).2.2.2
        k f ≡ 1 [ZMOD p] := by
  intro _ _ _ _ f hf
  exact multiJoin_combinatorialDegree_equivariant_modEq hact hZp
    (hpos.elim (fun hn ↦ by omega) (fun hp2 ↦
      one_le_multiJoin_dim_of_two_lt_prime hp2 hact hZp)) k f hf

private theorem generalized_zp_tucker_pos {p : ℕ} {n : ℕ} {ι : Fin (n + 1) → Type*}
    [LinearOrder (multiJoinVertex ι)]
    {S : ∀ i, AbstractSimplicialComplex (ι i)} {d : Fin (n + 1) → ℕ}
    (hact : ∀ i, MulAction (Multiplicative (ZMod p)) (ι i))
    (hZp : ∀ i, @IsZpCombinatorialSphere (ι i) p (S i) (d i) (hact i))
    (hpos : 1 ≤ ∑ i, d i + n) (k : ℕ)
    (ψ : SimplicialMap
      (AbstractSimplicialComplex.iterBd (multiJoin S) k).cone.toPreAbstractSimplicialComplex
      (multiJoin S).toPreAbstractSimplicialComplex)
    (hψeq :
      let _ : MulAction (Multiplicative (ZMod p)) (multiJoinVertex ι) :=
        multiJoinMulAction (Multiplicative (ZMod p)) hact;
      have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod p)) :=
        multiJoin_isSimplicialAction (Multiplicative (ZMod p)) hact
          (fun i ↦ (isZpCombinatorialSphere_iff.mp (hZp i)).2.1);
      let _ : MulAction (Multiplicative (ZMod p))
          (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) (multiJoin S) k) :=
        AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod p)) k;
      ∀ (g : Multiplicative (ZMod p))
        (v : AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) (multiJoin S) k),
        ψ (Sum.inl (g • v)) = g • ψ (Sum.inl v)) :
    False := by
  let K := multiJoin S
  let _ : MulAction (Multiplicative (ZMod p)) (multiJoinVertex ι) :=
    multiJoinMulAction (Multiplicative (ZMod p)) hact
  have hJm : IsZpCombinatorialSphere p K (∑ i, d i + n) :=
    multiJoin_isZpCombinatorialSphere p hact hZp
  obtain ⟨hp, hKact, _, hKS⟩ := isZpCombinatorialSphere_iff.mp hJm
  have _ : K.IsSimplicialAction (Multiplicative (ZMod p)) := hKact
  let _ : LinearOrder
      (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) K k ⊕ PUnit) :=
    sumLinearOrder (AbstractSimplicialComplex.iterBdLinearOrder K k) inferInstance
  let f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex :=
    ψ.comp (coneInlMap (AbstractSimplicialComplex.iterBd K k))
  have hext : ∀ x, f x = ψ (Sum.inl x) := fun x ↦ by
    rw [SimplicialMap.coe_comp, Function.comp_apply, coneInlMap_apply]
  have hfeq :
      have _ : K.IsSimplicialAction (Multiplicative (ZMod p)) := hKact;
      let _ : MulAction (Multiplicative (ZMod p))
          (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) K k) :=
        AbstractSimplicialComplex.iterBdMulAction K (Multiplicative (ZMod p)) k;
      IsEquivariantSimplicialMap f (Multiplicative (ZMod p)) := by
    intro _ _
    rw [isEquivariantSimplicialMap_iff]
    intro g v
    rw [hext, hext]
    exact hψeq g v
  have hzero_deg : combinatorialDegree hpos hKS k f = 0 :=
    combinatorialDegree_eq_zero_of_cone hpos hKS k f ψ hext
  have hmod : combinatorialDegree hpos hKS k f ≡ 1 [ZMOD p] :=
    combinatorialDegree_equivariant_modEq hpos hJm k f hfeq
  rw [hzero_deg] at hmod
  have hdvd : (p : ℤ) ∣ 1 := by simpa using Int.modEq_iff_dvd.mp hmod
  have hle := Int.le_of_dvd (by decide) hdvd
  have hp2 := hp.two_le
  omega

/-- **Theorem (`t1.8`, Generalized `ℤ_p`-Tucker's Lemma)**: unconditionally for any `n : ℕ`,
any family of `ℤ_p`-combinatorial spheres `S_i` (`i : Fin (n + 1)`), and any `k : ℕ`, there is
no simplicial map `ψ : Bd^k(S_0 * ⋯ * S_n).cone → S_0 * ⋯ * S_n` whose restriction to
`Bd^k(S_0 * ⋯ * S_n)` is `ℤ_p`-equivariant. -/
theorem generalized_zp_tucker {p : ℕ} {n : ℕ} {ι : Fin (n + 1) → Type*}
    {S : ∀ i, AbstractSimplicialComplex (ι i)} {d : Fin (n + 1) → ℕ}
    [d_eq : DecidableEq (multiJoinVertex ι)]
    (hact : ∀ i, MulAction (Multiplicative (ZMod p)) (ι i))
    (hZp : ∀ i, @IsZpCombinatorialSphere (ι i) p (S i) (d i) (hact i))
    (k : ℕ)
    (ψ : SimplicialMap
      (AbstractSimplicialComplex.iterBd (multiJoin S) k).cone.toPreAbstractSimplicialComplex
      (multiJoin S).toPreAbstractSimplicialComplex)
    (hψeq :
      let _ : MulAction (Multiplicative (ZMod p)) (multiJoinVertex ι) :=
        multiJoinMulAction (Multiplicative (ZMod p)) hact;
      have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod p)) :=
        multiJoin_isSimplicialAction (Multiplicative (ZMod p)) hact
          (fun i ↦ (isZpCombinatorialSphere_iff.mp (hZp i)).2.1);
      let _ : MulAction (Multiplicative (ZMod p))
          (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) (multiJoin S) k) :=
        AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod p)) k;
      ∀ (g : Multiplicative (ZMod p))
        (v : AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) (multiJoin S) k),
        ψ (Sum.inl (g • v)) = g • ψ (Sum.inl v)) :
    False := by
  classical
  let K := multiJoin S
  let _ : MulAction (Multiplicative (ZMod p)) (multiJoinVertex ι) :=
    multiJoinMulAction (Multiplicative (ZMod p)) hact
  have hJm : IsZpCombinatorialSphere p K (∑ i, d i + n) :=
    multiJoin_isZpCombinatorialSphere p hact hZp
  obtain ⟨hp, hKact, hKtriv, hKS⟩ := isZpCombinatorialSphere_iff.mp hJm
  have _ : K.IsSimplicialAction (Multiplicative (ZMod p)) := hKact
  rcases Nat.eq_zero_or_pos (∑ i, d i + n) with hzero | hpos
  · let B := AbstractSimplicialComplex.iterBd K k
    let _ : MulAction (Multiplicative (ZMod p))
        (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) K k) :=
      AbstractSimplicialComplex.iterBdMulAction K (Multiplicative (ZMod p)) k
    have hBact : B.IsSimplicialAction (Multiplicative (ZMod p)) :=
      AbstractSimplicialComplex.isSimplicialAction_iterBd K (Multiplicative (ZMod p)) k
    have hKS0 : IsFormanSphere K 0 := hzero ▸ hKS
    have hBS0 : IsFormanSphere B 0 := hKS0.iterBd k
    obtain ⟨c₀⟩ := hBS0.nonempty_realizationCell
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp c₀.2
    have hv₀_mem : ({v₀} : Finset _) ∈ B := hv₀ ▸ c₀.1.2
    let g : Multiplicative (ZMod p) := Multiplicative.ofAdd (1 : ZMod p)
    have hgv₀_mem : ({g • v₀} : Finset _) ∈ B := by
      have hsm := @AbstractSimplicialComplex.IsSimplicialAction.smul_mem _ B _ _ _ hBact g {v₀}
        hv₀_mem
      simpa using hsm
    have hcone1 : ({v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit) ∈ B.cone :=
      AbstractSimplicialComplex.disjSum_singleton_mem_cone hv₀_mem
    have hcone2 : ({g • v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit) ∈ B.cone :=
      AbstractSimplicialComplex.disjSum_singleton_mem_cone hgv₀_mem
    have himg1 :
        (({v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit)).image ψ ∈ K :=
      ψ.map_face' hcone1
    have himg2 :
        (({g • v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit)).image ψ ∈ K :=
      ψ.map_face' hcone2
    have hcard1 :
        ((({v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit)).image ψ).card ≤ 1 :=
      hKS0.isPure.card_le himg1
    have hcard2 :
        ((({g • v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit)).image ψ).card ≤ 1 :=
      hKS0.isPure.card_le himg2
    have hin1 : ψ (Sum.inl v₀) ∈
        (({v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit)).image ψ :=
      Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.mpr (Finset.mem_singleton_self v₀))
    have hap1 : ψ (Sum.inr PUnit.unit) ∈
        (({v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit)).image ψ :=
      Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self PUnit.unit))
    have hin2 : ψ (Sum.inl (g • v₀)) ∈
        (({g • v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit)).image ψ :=
      Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.mpr (Finset.mem_singleton_self (g • v₀)))
    have hap2 : ψ (Sum.inr PUnit.unit) ∈
        (({g • v₀} : Finset _).disjSum ({PUnit.unit} : Finset PUnit)).image ψ :=
      Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self PUnit.unit))
    have heq1 : ψ (Sum.inl v₀) = ψ (Sum.inr PUnit.unit) :=
      Finset.card_le_one.mp hcard1 _ hin1 _ hap1
    have heq2 : ψ (Sum.inl (g • v₀)) = ψ (Sum.inr PUnit.unit) :=
      Finset.card_le_one.mp hcard2 _ hin2 _ hap2
    have hfix_pt : g • ψ (Sum.inl v₀) = ψ (Sum.inl v₀) := by
      rw [← hψeq g v₀, heq2, heq1]
    have hstab :
        ({ψ (Sum.inl v₀)} : Finset (multiJoinVertex ι)).map
            ⟨(g • ·), MulAction.injective g⟩ =
          {ψ (Sum.inl v₀)} := by
      rw [Finset.map_singleton]
      exact congrArg singleton hfix_pt
    have hg1 : g = 1 :=
      (hasTrivialSimplexStabilizers_def K (Multiplicative (ZMod p))).mp hKtriv g
        (K.singleton_mem _) hstab
    have h10 : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd hg1
    have _ : Fact (1 < p) := ⟨hp.one_lt⟩
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_one p, ZMod.val_zero] at hv
    exact Nat.one_ne_zero hv
  · let hlinK : LinearOrder (multiJoinVertex ι) := linearOrderOfSTO WellOrderingRel
    let ψ' :
        @PreAbstractSimplicialComplex.SimplicialMap
          (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) K k ⊕ PUnit)
          (multiJoinVertex ι) hlinK.toDecidableEq
          (AbstractSimplicialComplex.iterBd K k).cone.toPreAbstractSimplicialComplex
          K.toPreAbstractSimplicialComplex :=
      AbstractSimplicialComplex.simplicialMapCast (d₁ := d_eq) (d₂ := hlinK.toDecidableEq) ψ
    exact @generalized_zp_tucker_pos p n ι hlinK S d hact hZp hpos k ψ' hψeq

/-- **Theorem (`t1.8`, `IsEquivariantSimplicialMap` packaging)**: same nonexistence statement with
equivariance packaged as `IsEquivariantSimplicialMap (ψ.comp (coneInlMap _))`. -/
theorem generalized_zp_tucker_not_isEquivariant {p : ℕ} {n : ℕ} {ι : Fin (n + 1) → Type*}
    {S : ∀ i, AbstractSimplicialComplex (ι i)} {d : Fin (n + 1) → ℕ}
    [DecidableEq (multiJoinVertex ι)]
    (hact : ∀ i, MulAction (Multiplicative (ZMod p)) (ι i))
    (hZp : ∀ i, @IsZpCombinatorialSphere (ι i) p (S i) (d i) (hact i))
    (k : ℕ)
    [DecidableEq
      (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) (multiJoin S) k ⊕ PUnit)]
    (ψ : SimplicialMap
      (AbstractSimplicialComplex.iterBd (multiJoin S) k).cone.toPreAbstractSimplicialComplex
      (multiJoin S).toPreAbstractSimplicialComplex)
    (hψeq :
      let _ : MulAction (Multiplicative (ZMod p)) (multiJoinVertex ι) :=
        multiJoinMulAction (Multiplicative (ZMod p)) hact;
      have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod p)) :=
        multiJoin_isSimplicialAction (Multiplicative (ZMod p)) hact
          (fun i ↦ (isZpCombinatorialSphere_iff.mp (hZp i)).2.1);
      let _ : MulAction (Multiplicative (ZMod p))
          (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) (multiJoin S) k) :=
        AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod p)) k;
      IsEquivariantSimplicialMap
        (ψ.comp (coneInlMap (AbstractSimplicialComplex.iterBd (multiJoin S) k)))
        (Multiplicative (ZMod p))) :
    False := by
  let _ : MulAction (Multiplicative (ZMod p)) (multiJoinVertex ι) :=
    multiJoinMulAction (Multiplicative (ZMod p)) hact
  have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod p)) :=
    multiJoin_isSimplicialAction (Multiplicative (ZMod p)) hact
      (fun i ↦ (isZpCombinatorialSphere_iff.mp (hZp i)).2.1)
  let _ : MulAction (Multiplicative (ZMod p))
      (AbstractSimplicialComplex.iterBdVertex (multiJoinVertex ι) (multiJoin S) k) :=
    AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod p)) k
  refine generalized_zp_tucker hact hZp k ψ fun g v ↦ ?_
  have h := (isEquivariantSimplicialMap_iff.mp hψeq) g v
  simpa [SimplicialMap.coe_comp, coneInlMap_apply] using h

end GeneralizedTucker

section NonVacuityWitnesses

/-- Joint non-vacuity witness for Lemma `l4.9` and Theorem `t1.7` on `S^1 = ∂Δ^2` (`p = 3`,
`d = 1`, `k = 0`) with a non-trivial `ℤ_3`-equivariant rotation map: `Odd 1` holds and
`deg(f) ≡ 1 [ZMOD 3]`. -/
theorem witness_t1_7_and_l4_9_s1_rotation :
    let _ : MulAction (Multiplicative (ZMod 3)) (Fin 3) := zmodFinMulAction 2;
    let S1 := AbstractSimplicialComplex.standardSuccSimplexBoundary 1;
    let hZp := s1Sphere_isZpCombinatorialSphere;
    have _ : S1.IsSimplicialAction (Multiplicative (ZMod 3)) :=
      (isZpCombinatorialSphere_iff.mp hZp).2.1;
    let f := S1.smulSimplicialMap (Multiplicative.ofAdd (1 : ZMod 3));
    Odd (1 : ℕ) ∧
      combinatorialDegree (by decide : 1 ≤ 1)
        (isZpCombinatorialSphere_iff.mp hZp).2.2.2 0 f ≡ 1 [ZMOD 3] := by
  let _ : MulAction (Multiplicative (ZMod 3)) (Fin 3) := zmodFinMulAction 2
  let S1 := AbstractSimplicialComplex.standardSuccSimplexBoundary 1
  let hZp := s1Sphere_isZpCombinatorialSphere
  have _ : S1.IsSimplicialAction (Multiplicative (ZMod 3)) :=
    (isZpCombinatorialSphere_iff.mp hZp).2.1
  let f := S1.smulSimplicialMap (Multiplicative.ofAdd (1 : ZMod 3))
  refine ⟨odd_dim_of_isZpCombinatorialSphere hZp (by decide),
    combinatorialDegree_equivariant_modEq (by decide) hZp 0 f ?_⟩
  rw [isEquivariantSimplicialMap_iff]
  intro g v
  simp only [f, AbstractSimplicialComplex.smulSimplicialMap_apply]
  let v' : Fin 3 := v
  change Multiplicative.ofAdd (1 : ZMod 3) • (g • v') =
    g • (Multiplicative.ofAdd (1 : ZMod 3) • v')
  rw [← mul_smul, ← mul_smul, mul_comm (Multiplicative.ofAdd (1 : ZMod 3)) g]

/-- Joint non-vacuity witness for Theorem `t1.9` (`multiJoin_combinatorialDegree_equivariant_modEq`
and `_of_one_le_or_two_lt_prime`) on the `ℤ_2`-combinatorial `1`-sphere `S^0 * S^0` (`n = 1`,
`d = ![0, 0]`, `p = 2`, `k = 0`) with the `ℤ_2`-equivariant identity map (and `deg = 1`). -/
theorem witness_t1_9_s0_join_s0 :
    let ι : Fin 2 → Type := fun _ ↦ Fin 2;
    let S : ∀ i, AbstractSimplicialComplex (ι i) :=
      fun _ ↦ AbstractSimplicialComplex.standardSuccSimplexBoundary 0;
    let d : Fin 2 → ℕ := fun _ ↦ 0;
    let hact : ∀ i, MulAction (Multiplicative (ZMod 2)) (ι i) := fun _ ↦ zmodFinMulAction 1;
    let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder (fun _ ↦ inferInstance);
    let _ : MulAction (Multiplicative (ZMod 2)) (multiJoinVertex ι) :=
      multiJoinMulAction (Multiplicative (ZMod 2)) hact;
    let f : SimplicialMap
        (AbstractSimplicialComplex.iterBd (multiJoin S) 0).toPreAbstractSimplicialComplex
        (multiJoin S).toPreAbstractSimplicialComplex :=
      SimplicialMap.id (multiJoin S).toPreAbstractSimplicialComplex;
    let hZp : ∀ i, @IsZpCombinatorialSphere (ι i) 2 (S i) (d i) (hact i) :=
      fun _ ↦ s0Sphere_isZpCombinatorialSphere;
    combinatorialDegree (by decide : 1 ≤ ∑ i, d i + 1)
        (isZpCombinatorialSphere_iff.mp (multiJoin_isZpCombinatorialSphere 2 hact hZp)).2.2.2
        0 f ≡ 1 [ZMOD 2] ∧
      combinatorialDegree (by decide : 1 ≤ ∑ i, d i + 1)
        (isZpCombinatorialSphere_iff.mp (multiJoin_isZpCombinatorialSphere 2 hact hZp)).2.2.2
        0 f = 1 := by
  let ι : Fin 2 → Type := fun _ ↦ Fin 2
  let S : ∀ i, AbstractSimplicialComplex (ι i) :=
    fun _ ↦ AbstractSimplicialComplex.standardSuccSimplexBoundary 0
  let d : Fin 2 → ℕ := fun _ ↦ 0
  let hact : ∀ i, MulAction (Multiplicative (ZMod 2)) (ι i) := fun _ ↦ zmodFinMulAction 1
  let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder (fun _ ↦ inferInstance)
  let _ : MulAction (Multiplicative (ZMod 2)) (multiJoinVertex ι) :=
    multiJoinMulAction (Multiplicative (ZMod 2)) hact
  let f : SimplicialMap
      (AbstractSimplicialComplex.iterBd (multiJoin S) 0).toPreAbstractSimplicialComplex
      (multiJoin S).toPreAbstractSimplicialComplex :=
    SimplicialMap.id (multiJoin S).toPreAbstractSimplicialComplex
  let hZp : ∀ i, @IsZpCombinatorialSphere (ι i) 2 (S i) (d i) (hact i) :=
    fun _ ↦ s0Sphere_isZpCombinatorialSphere
  have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod 2)) :=
    @multiJoin_isSimplicialAction (Multiplicative (ZMod 2)) _ _ ι S hact
      (fun _ ↦
        let _ := zmodFinMulAction 1
        (isZpCombinatorialSphere_iff.mp s0Sphere_isZpCombinatorialSphere).2.1)
  let _ := AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod 2)) 0
  refine ⟨multiJoin_combinatorialDegree_equivariant_modEq_of_one_le_or_two_lt_prime
    hact hZp (Or.inl (by decide)) 0 f (by
      rw [isEquivariantSimplicialMap_iff]
      intro _ _; simp only [f, SimplicialMap.id_apply]; rfl), ?_⟩
  have hS := (isZpCombinatorialSphere_iff.mp (multiJoin_isZpCombinatorialSphere 2 hact hZp)).2.2.2
  obtain ⟨c, hc⟩ :=
    (AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mp
      hS.isOrientablePseudomanifold).2.2
  refine (eq_combinatorialDegree_of_isFundamentalChain (by decide) hS 0 f hc ?_).symm
  rw [subdivisionChainEndo_apply, AbstractSimplicialComplex.iterSdMap_zero, LinearMap.id_apply,
    one_smul]
  change OrderedSimplicialChain.map ℤ (SimplicialMap.id _) (∑ i, d i + 1) c = c
  simp only [OrderedSimplicialChain.map_id, LinearMap.id_apply]

/-- Joint non-vacuity witness for the sphere, action, and boundary-equivariance hypotheses of
Theorem `t1.8` (`generalized_zp_tucker`) across all three regimes: `S^0` (`n = 0, d = 0, p = 2`),
`S^0 * S^0` (`n = 1, p = 2`), and `S^1` (`n = 0, d = 1, p = 3`). -/
theorem witness_t1_8_hypotheses_inhabited :
    (let ι : Fin 1 → Type := fun _ ↦ Fin 2;
      let S : ∀ i, AbstractSimplicialComplex (ι i) :=
        fun _ ↦ AbstractSimplicialComplex.standardSuccSimplexBoundary 0;
      let hact : ∀ i, MulAction (Multiplicative (ZMod 2)) (ι i) := fun _ ↦ zmodFinMulAction 1;
      let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder (fun _ ↦ inferInstance);
      let _ := multiJoinMulAction (Multiplicative (ZMod 2)) hact;
      have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod 2)) :=
        @multiJoin_isSimplicialAction (Multiplicative (ZMod 2)) _ _ ι S hact
          (fun _ ↦
            let _ := zmodFinMulAction 1
            (isZpCombinatorialSphere_iff.mp s0Sphere_isZpCombinatorialSphere).2.1);
      let _ := AbstractSimplicialComplex.iterBdMulAction (multiJoin S)
        (Multiplicative (ZMod 2)) 0;
      (∀ i, @IsZpCombinatorialSphere (ι i) 2 (S i) 0 (hact i)) ∧
        ∃ f : SimplicialMap
            (AbstractSimplicialComplex.iterBd (multiJoin S) 0).toPreAbstractSimplicialComplex
            (multiJoin S).toPreAbstractSimplicialComplex,
          IsEquivariantSimplicialMap f (Multiplicative (ZMod 2))) ∧
    (let ι : Fin 2 → Type := fun _ ↦ Fin 2;
      let S : ∀ i, AbstractSimplicialComplex (ι i) :=
        fun _ ↦ AbstractSimplicialComplex.standardSuccSimplexBoundary 0;
      let hact : ∀ i, MulAction (Multiplicative (ZMod 2)) (ι i) := fun _ ↦ zmodFinMulAction 1;
      let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder (fun _ ↦ inferInstance);
      let _ := multiJoinMulAction (Multiplicative (ZMod 2)) hact;
      have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod 2)) :=
        @multiJoin_isSimplicialAction (Multiplicative (ZMod 2)) _ _ ι S hact
          (fun _ ↦
            let _ := zmodFinMulAction 1
            (isZpCombinatorialSphere_iff.mp s0Sphere_isZpCombinatorialSphere).2.1);
      let _ := AbstractSimplicialComplex.iterBdMulAction (multiJoin S)
        (Multiplicative (ZMod 2)) 0;
      (∀ i, @IsZpCombinatorialSphere (ι i) 2 (S i) 0 (hact i)) ∧
        ∃ f : SimplicialMap
            (AbstractSimplicialComplex.iterBd (multiJoin S) 0).toPreAbstractSimplicialComplex
            (multiJoin S).toPreAbstractSimplicialComplex,
          IsEquivariantSimplicialMap f (Multiplicative (ZMod 2))) ∧
    (let ι : Fin 1 → Type := fun _ ↦ Fin 3;
      let S : ∀ i, AbstractSimplicialComplex (ι i) :=
        fun _ ↦ AbstractSimplicialComplex.standardSuccSimplexBoundary 1;
      let hact : ∀ i, MulAction (Multiplicative (ZMod 3)) (ι i) := fun _ ↦ zmodFinMulAction 2;
      let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder (fun _ ↦ inferInstance);
      let _ := multiJoinMulAction (Multiplicative (ZMod 3)) hact;
      have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod 3)) :=
        @multiJoin_isSimplicialAction (Multiplicative (ZMod 3)) _ _ ι S hact
          (fun _ ↦
            let _ := zmodFinMulAction 2
            (isZpCombinatorialSphere_iff.mp s1Sphere_isZpCombinatorialSphere).2.1);
      let _ := AbstractSimplicialComplex.iterBdMulAction (multiJoin S)
        (Multiplicative (ZMod 3)) 0;
      (∀ i, @IsZpCombinatorialSphere (ι i) 3 (S i) 1 (hact i)) ∧
        ∃ f : SimplicialMap
            (AbstractSimplicialComplex.iterBd (multiJoin S) 0).toPreAbstractSimplicialComplex
            (multiJoin S).toPreAbstractSimplicialComplex,
          IsEquivariantSimplicialMap f (Multiplicative (ZMod 3))) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let ι : Fin 1 → Type := fun _ ↦ Fin 2
    let S : ∀ i, AbstractSimplicialComplex (ι i) :=
      fun _ ↦ AbstractSimplicialComplex.standardSuccSimplexBoundary 0
    let hact : ∀ i, MulAction (Multiplicative (ZMod 2)) (ι i) := fun _ ↦ zmodFinMulAction 1
    let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder (fun _ ↦ inferInstance)
    let _ := multiJoinMulAction (Multiplicative (ZMod 2)) hact
    have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod 2)) :=
      @multiJoin_isSimplicialAction (Multiplicative (ZMod 2)) _ _ ι S hact
        (fun _ ↦
          let _ := zmodFinMulAction 1
          (isZpCombinatorialSphere_iff.mp s0Sphere_isZpCombinatorialSphere).2.1)
    let _ := AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod 2)) 0
    refine ⟨fun _ ↦ s0Sphere_isZpCombinatorialSphere, SimplicialMap.id _, ?_⟩
    rw [isEquivariantSimplicialMap_iff]
    intro _ _; simp only [SimplicialMap.id_apply]
  · dsimp only
    let ι : Fin 2 → Type := fun _ ↦ Fin 2
    let S : ∀ i, AbstractSimplicialComplex (ι i) :=
      fun _ ↦ AbstractSimplicialComplex.standardSuccSimplexBoundary 0
    let hact : ∀ i, MulAction (Multiplicative (ZMod 2)) (ι i) := fun _ ↦ zmodFinMulAction 1
    let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder (fun _ ↦ inferInstance)
    let _ := multiJoinMulAction (Multiplicative (ZMod 2)) hact
    have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod 2)) :=
      @multiJoin_isSimplicialAction (Multiplicative (ZMod 2)) _ _ ι S hact
        (fun _ ↦
          let _ := zmodFinMulAction 1
          (isZpCombinatorialSphere_iff.mp s0Sphere_isZpCombinatorialSphere).2.1)
    let _ := AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod 2)) 0
    refine ⟨fun _ ↦ s0Sphere_isZpCombinatorialSphere, SimplicialMap.id _, ?_⟩
    rw [isEquivariantSimplicialMap_iff]
    intro _ _; simp only [SimplicialMap.id_apply]
  · dsimp only
    let ι : Fin 1 → Type := fun _ ↦ Fin 3
    let S : ∀ i, AbstractSimplicialComplex (ι i) :=
      fun _ ↦ AbstractSimplicialComplex.standardSuccSimplexBoundary 1
    let hact : ∀ i, MulAction (Multiplicative (ZMod 3)) (ι i) := fun _ ↦ zmodFinMulAction 2
    let _ : LinearOrder (multiJoinVertex ι) := multiJoinLinearOrder (fun _ ↦ inferInstance)
    let _ := multiJoinMulAction (Multiplicative (ZMod 3)) hact
    have _ : (multiJoin S).IsSimplicialAction (Multiplicative (ZMod 3)) :=
      @multiJoin_isSimplicialAction (Multiplicative (ZMod 3)) _ _ ι S hact
        (fun _ ↦
          let _ := zmodFinMulAction 2
          (isZpCombinatorialSphere_iff.mp s1Sphere_isZpCombinatorialSphere).2.1)
    let _ := AbstractSimplicialComplex.iterBdMulAction (multiJoin S) (Multiplicative (ZMod 3)) 0
    refine ⟨fun _ ↦ s1Sphere_isZpCombinatorialSphere, SimplicialMap.id _, ?_⟩
    rw [isEquivariantSimplicialMap_iff]
    intro _ _; simp only [SimplicialMap.id_apply]

end NonVacuityWitnesses

end Papers.arxiv_2511_10319
