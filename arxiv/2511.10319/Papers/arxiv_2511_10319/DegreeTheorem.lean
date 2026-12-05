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

public import Papers.arxiv_2511_10319.OrientabilityAndDegree
public import Papers.arxiv_2511_10319.SubdivisionSpheres

import Mathlib.Data.Int.ModEq
import Mathlib.Order.Extension.Linear

/-!
# Section 4 (Part 2): Combinatorial Degree, Co-Trajectories, and Theorem 1.7

Formalizes the remainder of Section 4 and Theorem 1.7 of arXiv:2511.10319 over `ℤ`:

- `d4.6` (`subdivisionChainEndo`, `subdivisionChainEndo_comm`, `combinatorialDegree`,
  `combinatorialDegree_spec`, `eq_combinatorialDegree_of_isFundamentalChain`,
  `combinatorialDegree_eq_zero_of_cone`): combinatorial degree of a simplicial map `Bd^k(S) → S`
  on a combinatorial `d`-sphere (`1 ≤ d`).
- `R4.8` (`combinatorialDegree_apply_criticalChain`): action of `Sd^k_d ∘ f_d` on the top
  critical chain `τ⃗^(V)`.
- `L4.9` (`existsUnique_coVTrajectory_zero`, `coVTrajectory_zero_weight_eq_one`): existence,
  uniqueness, and weight `1` of the co-`V`-trajectory from the unique critical `0`-simplex `v` to
  any `0`-simplex `u` (`1 ≤ d`).
- `C4.8` (`innerProd_coCriticalChain_zero_single`): `⟨v⃖^(V), u⟩ = 1` for every `0`-cell `u`
  (`1 ≤ d`).
- `l4.9` (`odd_dim_of_isZpCombinatorialSphere`): every `ℤ_p`-combinatorial `d`-sphere with prime
  `p > 2` has odd dimension `d` (proved via `t1.10` for all `d : ℕ`).
- `t1.7` (`combinatorialDegree_equivariant_modEq`): for every `ℤ_p`-combinatorial `d`-sphere
  (`1 ≤ d`) and `ℤ_p`-equivariant simplicial map `f : Bd^k(S) → S`, `deg(f) ≡ 1 (mod p)`.

## Source correspondence

- `Hopf-trace_JV_.tex`: `d4.6` (L782–787), `R4.8` (L870–872),
  `L4.9` (L875–896), `C4.8` (L900–912), `l4.9` (L916–937), `t1.7` (L154–157, L940–976).
-/

public section

open Finset TauCeti PreAbstractSimplicialComplex

namespace Papers.arxiv_2511_10319

section CombinatorialDegreeDef

/-- The chain-complex endomorphism `Sd^k_# ∘ f_# : C_#(Bd^k K; ℤ) → C_#(Bd^k K; ℤ)` associated
with a simplicial map `f : Bd^k K → K`. -/
noncomputable def subdivisionChainEndo {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    (q : ℕ) :
    let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdLinearOrder K k;
    OrderedSimplicialChain (AbstractSimplicialComplex.iterBd K k) ℤ q →ₗ[ℤ]
      OrderedSimplicialChain (AbstractSimplicialComplex.iterBd K k) ℤ q :=
  let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdLinearOrder K k
  AbstractSimplicialComplex.iterSdMap K ℤ k q ∘ₗ OrderedSimplicialChain.map ℤ f q

/-- Definitional equation for `subdivisionChainEndo`. -/
theorem subdivisionChainEndo_def {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    (q : ℕ) :
    subdivisionChainEndo K k f q =
      (let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
        AbstractSimplicialComplex.iterBdLinearOrder K k;
      AbstractSimplicialComplex.iterSdMap K ℤ k q ∘ₗ OrderedSimplicialChain.map ℤ f q) := by
  rfl

/-- Evaluation of `subdivisionChainEndo`. -/
@[simp]
theorem subdivisionChainEndo_apply {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    (q : ℕ)
    (z : let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdLinearOrder K k;
      OrderedSimplicialChain (AbstractSimplicialComplex.iterBd K k) ℤ q) :
    let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdLinearOrder K k;
    subdivisionChainEndo K k f q z =
      AbstractSimplicialComplex.iterSdMap K ℤ k q (OrderedSimplicialChain.map ℤ f q z) := by
  rfl

/-- `subdivisionChainEndo` commutes with the alternating simplicial boundary. -/
theorem subdivisionChainEndo_comm {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    (q : ℕ) :
    let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdLinearOrder K k;
    OrderedSimplicialChain.boundary ℤ q ∘ₗ subdivisionChainEndo K k f (q + 1) =
      subdivisionChainEndo K k f q ∘ₗ OrderedSimplicialChain.boundary ℤ q := by
  intro _
  let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdLinearOrder K k
  rw [subdivisionChainEndo_def, subdivisionChainEndo_def, ← LinearMap.comp_assoc,
    AbstractSimplicialComplex.boundary_comp_iterSdMap, LinearMap.comp_assoc,
    OrderedSimplicialChain.boundary_comp_map, ← LinearMap.comp_assoc]

/-- **Combinatorial degree (`d4.6`)**: for a combinatorial `d`-sphere `K` (`1 ≤ d`) and a
simplicial map `f : Bd^k K → K`, the degree of `Sd^k_# ∘ f_#` on `Bd^k K`. -/
noncomputable def combinatorialDegree {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex) : ℤ :=
  let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdLinearOrder K k
  chainMapDegree hd (hS.iterBd k) (subdivisionChainEndo K k f)
    (subdivisionChainEndo_comm K k f)

/-- On every fundamental `d`-chain `c` of `Bd^k K`, `subdivisionChainEndo K k f d c` equals
`combinatorialDegree hd hS k f • c`. -/
theorem combinatorialDegree_spec {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    {c : let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
        AbstractSimplicialComplex.iterBdLinearOrder K k;
      OrderedSimplicialChain (AbstractSimplicialComplex.iterBd K k) ℤ d}
    (hc : let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
        AbstractSimplicialComplex.iterBdLinearOrder K k;
      (AbstractSimplicialComplex.iterBd K k).IsFundamentalChain d c) :
    let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdLinearOrder K k;
    subdivisionChainEndo K k f d c = combinatorialDegree hd hS k f • c :=
  let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdLinearOrder K k
  chainMapDegree_spec hd (hS.iterBd k) (subdivisionChainEndo K k f)
    (subdivisionChainEndo_comm K k f) hc

/-- Characterization of `combinatorialDegree` via any fundamental `d`-chain on `Bd^k K`. -/
theorem eq_combinatorialDegree_of_isFundamentalChain {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    {c : let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
        AbstractSimplicialComplex.iterBdLinearOrder K k;
      OrderedSimplicialChain (AbstractSimplicialComplex.iterBd K k) ℤ d}
    (hc : let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
        AbstractSimplicialComplex.iterBdLinearOrder K k;
      (AbstractSimplicialComplex.iterBd K k).IsFundamentalChain d c)
    {m : ℤ}
    (hm : let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
        AbstractSimplicialComplex.iterBdLinearOrder K k;
      subdivisionChainEndo K k f d c = m • c) :
    m = combinatorialDegree hd hS k f :=
  let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdLinearOrder K k
  eq_chainMapDegree_of_isFundamentalChain hd (hS.iterBd k) (subdivisionChainEndo K k f)
    (subdivisionChainEndo_comm K k f) hc hm

/-- **Remark (`R4.8`)**: for a combinatorial `d`-sphere `K` (`1 ≤ d`) and any gradient discrete
vector field `V` on `Bd^k K` with exactly two critical simplices `v` (dimension `0`) and `τ`
(dimension `d`), `(Sd^k_d ∘ f_d)(τ⃗^(V)) = deg(f) • τ⃗^(V)`. -/
theorem combinatorialDegree_apply_criticalChain {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    {V : (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : (AbstractSimplicialComplex.iterBd K k).faces.Finite)
    {v τ : Finset (AbstractSimplicialComplex.iterBdVertex ι K k)}
    (hvc : v.card = 1) (hτc : τ.card = d + 1) (hne : v ≠ τ)
    (hcrit : ∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ) :
    let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdLinearOrder K k;
    subdivisionChainEndo K k f d (V.criticalChain hgrad hfin ℤ d τ) =
      combinatorialDegree hd hS k f • V.criticalChain hgrad hfin ℤ d τ := by
  let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdLinearOrder K k
  have hBS := hS.iterBd k
  exact combinatorialDegree_spec hd hS k f
    (criticalChain_isFundamentalChain hd hBS.isPseudomanifold hBS.isClosedWeakPseudomanifold
      hgrad hfin hvc hτc hne hcrit)

/-- Any simplicial map `Bd^k K → K` (`1 ≤ d`) extending over the cone `(Bd^k K).cone → K` has
combinatorial degree `0`. -/
theorem combinatorialDegree_eq_zero_of_cone {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    (ψ : SimplicialMap (AbstractSimplicialComplex.iterBd K k).cone.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    (hext : ∀ x, f x = ψ (Sum.inl x)) :
    combinatorialDegree hd hS k f = 0 := by
  classical
  let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdLinearOrder K k
  let B := AbstractSimplicialComplex.iterBd K k
  have hBS : IsFormanSphere B d := hS.iterBd k
  obtain ⟨c, hc⟩ :=
    (AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mp hBS.isOrientablePseudomanifold).2.2
  have hcyc : B.outBoundary ℤ d c = 0 :=
    ((AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hd
      hBS.isClosedWeakPseudomanifold).mp hc).2
  have hzero :
      OrderedSimplicialChain.map ℤ (ψ.comp (coneInlMap B)) d c = 0 :=
    cone_map_cycle_eq_zero hd (fun τ hτ ↦ hS.isPure.card_le hτ) ψ hcyc
  have hf_eq : f = ψ.comp (coneInlMap B) := by
    apply DFunLike.ext; intro x
    rw [hext, SimplicialMap.coe_comp, Function.comp_apply, coneInlMap_apply]
  have hf_zero : OrderedSimplicialChain.map ℤ f d c = 0 := by
    rw [hf_eq]; exact hzero
  have hphi_zero : subdivisionChainEndo K k f d c = 0 := by
    rw [subdivisionChainEndo_apply, hf_zero, map_zero]
  let _ : Nonempty (B.RealizationCell d) := hBS.nonempty_realizationCell
  exact (eq_combinatorialDegree_of_isFundamentalChain hd hS k f hc
    (by rw [hphi_zero, zero_smul])).symm

end CombinatorialDegreeDef

section CoTrajectoriesAndParity

private theorem exists_other_vertex_of_paired {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {V : K.FormanVectorField} {d : ℕ} (hd : 1 ≤ d)
    {v τ : Finset ι} (hτc : τ.card = d + 1)
    (hcrit : ∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ)
    {w : Finset ι} (hwK : w ∈ K) (hwc : w.card = 1) (hwne : w ≠ v) :
    ∃ (e w' : Finset ι), (w, e) ∈ V.pairs ∧ w' ∈ K ∧ w'.card = 1 ∧ w' ⊂ e ∧ w' ≠ w := by
  classical
  have hw_not_crit : ¬ V.IsCritical w := fun h ↦ by
    rcases (hcrit w).mp h with rfl | rfl
    · exact hwne rfl
    · omega
  have hw_not_down : ¬ V.IsDownPaired w := by
    rintro ⟨_, α, hne, hαw⟩
    have hc := V.card_add_one_of_mem hαw
    have hpos := Finset.card_pos.mpr hne
    omega
  have hw_up : V.IsUpPaired w := by
    rcases V.isCritical_or_isUpPaired_or_isDownPaired hwK with h | h | h
    · exact (hw_not_crit h).elim
    · exact h
    · exact (hw_not_down h).elim
  obtain ⟨e, hwe⟩ := hw_up.2
  have heK : e ∈ K := V.upper_mem hwe
  have hec : e.card = 2 := by have := V.card_add_one_of_mem hwe; omega
  have hwe_sub : w ⊂ e := V.ssubset_of_mem hwe
  let w' : Finset ι := e \ w
  have hw'_card : w'.card = 1 := by
    rw [Finset.card_sdiff_of_subset hwe_sub.subset, hec, hwc]
  have hw'_K : w' ∈ K :=
    (K.isRelLowerSet_faces heK).2 Finset.sdiff_subset (Finset.card_pos.mp (by omega))
  have hw'_ssub : w' ⊂ e := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, fun h ↦ by
      have hc := congrArg Finset.card h; rw [hw'_card, hec] at hc; omega⟩
  have hw'_ne : w' ≠ w := fun h ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < w'.card)
    exact (Finset.mem_sdiff.mp hx).2 (h ▸ hx)
  exact ⟨e, w', hwe, hw'_K, hw'_card, hw'_ssub, hw'_ne⟩

private theorem eq_of_subset_pair_ne {ι : Type*} {e w w₁ w₂ : Finset ι}
    (hec : e.card = 2) (hwc : w.card = 1) (hw₁c : w₁.card = 1) (hw₂c : w₂.card = 1)
    (hwe : w ⊆ e) (hw₁e : w₁ ⊆ e) (hw₂e : w₂ ⊆ e)
    (hne₁ : w₁ ≠ w) (hne₂ : w₂ ≠ w) : w₁ = w₂ := by
  classical
  have hsub : ∀ {w' : Finset ι}, w'.card = 1 → w' ⊆ e → w' ≠ w → w' = e \ w := by
    intro w' hw'c hw'e hw'ne
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hw'c
    have hx_e : x ∈ e := hw'e (Finset.mem_singleton_self x)
    have hx_nw : x ∉ w := fun hxw ↦ hw'ne (by
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hwc
      rw [Finset.mem_singleton] at hxw
      rw [hxw])
    exact Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hx_e, hx_nw⟩))
      (by rw [Finset.card_sdiff_of_subset hwe, hec, hwc, Finset.card_singleton])
  exact (hsub hw₁c hw₁e hne₁).trans (hsub hw₂c hw₂e hne₂).symm

private def coVCons {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.FormanVectorField} {q : ℕ}
    (R : V.CoVTrajectory q) {w' e : Finset ι}
    (hw'K : w' ∈ K) (hw'c : w'.card = q + 1) (heK : e ∈ K) (hec : e.card = q + 2)
    (hpair : (R.init, e) ∈ V.pairs) (hfac : w' ⊂ e) (hne : w' ≠ R.init) :
    V.CoVTrajectory q where
  len := R.len + 1
  beta i := Fin.cases w' R.beta i
  tau i := Fin.cases e R.tau i
  beta_mem i := Fin.cases ⟨hw'K, hw'c⟩ R.beta_mem i
  tau_mem i := Fin.cases ⟨heK, hec⟩ R.tau_mem i
  paired i := by
    induction i using Fin.cases with
    | zero => exact hpair
    | succ j => exact R.paired j
  facet i := by
    induction i using Fin.cases with
    | zero => exact hfac
    | succ j => exact R.facet j
  ne_step i := by
    induction i using Fin.cases with
    | zero => exact hne
    | succ j => exact R.ne_step j

private def coVTake {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.FormanVectorField} {q : ℕ} (Q : V.CoVTrajectory q) (k : ℕ) (hk : k ≤ Q.len) :
    V.CoVTrajectory q where
  len := k
  beta i := Q.beta ⟨i, by have := i.isLt; omega⟩
  tau i := Q.tau ⟨i, by have := i.isLt; omega⟩
  beta_mem i := Q.beta_mem _
  tau_mem i := Q.tau_mem _
  paired i := by
    have hlt : (i : ℕ) < Q.len := lt_of_lt_of_le i.isLt hk
    rw [show (⟨(i.succ : ℕ), by have := i.succ.isLt; omega⟩ : Fin (Q.len + 1)) =
        (⟨i, hlt⟩ : Fin Q.len).succ from Fin.ext (by simp [Fin.val_succ])]
    exact Q.paired ⟨i, hlt⟩
  facet i := Q.facet ⟨i, lt_of_lt_of_le i.isLt hk⟩
  ne_step i := by
    have hlt : (i : ℕ) < Q.len := lt_of_lt_of_le i.isLt hk
    rw [show (⟨(i.castSucc : ℕ), by have := i.castSucc.isLt; omega⟩ : Fin (Q.len + 1)) =
        (⟨i, hlt⟩ : Fin Q.len).castSucc from Fin.ext (by simp [Fin.val_castSucc]),
      show (⟨(i.succ : ℕ), by have := i.succ.isLt; omega⟩ : Fin (Q.len + 1)) =
        (⟨i, hlt⟩ : Fin Q.len).succ from Fin.ext (by simp [Fin.val_succ])]
    exact Q.ne_step ⟨i, hlt⟩

private theorem coVTraj_unique_by_len {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.FormanVectorField} (hgrad : V.IsGradient) (v : Finset ι) :
    ∀ (n : ℕ) (Q₁ Q₂ : V.CoVTrajectory 0), Q₁.len = n →
      Q₁.init = v → Q₂.init = v → Q₁.term = Q₂.term → Q₁ = Q₂ := by
  intro n
  induction n with
  | zero =>
    intro Q₁ Q₂ hlen1 hi1 hi2 ht
    have hlen2 : Q₂.len = 0 := by
      by_contra hnz
      have ht1 : Q₁.term = v := (FormanVectorField.CoVTrajectory.init_eq_term_of_len_zero
        hlen1).symm.trans hi1
      exact hgrad.no_closed_coVTrajectory Q₂ (Nat.pos_of_ne_zero hnz)
        (ht.symm.trans (ht1.trans hi2.symm))
    refine FormanVectorField.CoVTrajectory.ext (hlen1.trans hlen2.symm) fun i ↦ ?_
    have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi0
    exact hi1.trans hi2.symm
  | succ n ih =>
    intro Q₁ Q₂ hlen1 hi1 hi2 ht
    have hpos2 : 0 < Q₂.len := by
      by_contra h0
      have hlen2 : Q₂.len = 0 := by omega
      have ht2 : Q₂.term = v := (FormanVectorField.CoVTrajectory.init_eq_term_of_len_zero
        hlen2).symm.trans hi2
      exact hgrad.no_closed_coVTrajectory Q₁ (by omega) (ht.trans (ht2.trans hi1.symm))
    obtain ⟨m, hlen2⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos2)
    let i₁ : Fin Q₁.len := ⟨n, by omega⟩
    let i₂ : Fin Q₂.len := ⟨m, by omega⟩
    have hs1 : i₁.succ = Fin.last Q₁.len := Fin.ext (by simp [i₁, hlen1])
    have hs2 : i₂.succ = Fin.last Q₂.len := Fin.ext (by simp [i₂, hlen2])
    have hp1 : (Q₁.term, Q₁.tau i₁) ∈ V.pairs := by
      rw [FormanVectorField.CoVTrajectory.term_def, ← hs1]; exact Q₁.paired i₁
    have hp2 : (Q₁.term, Q₂.tau i₂) ∈ V.pairs := by
      rw [ht, FormanVectorField.CoVTrajectory.term_def, ← hs2]; exact Q₂.paired i₂
    have hτeq : Q₁.tau i₁ = Q₂.tau i₂ := V.pairUp_unique hp1 hp2
    let T₁ := coVTake Q₁ n (by omega)
    let T₂ := coVTake Q₂ m (by omega)
    have hT₁_term : T₁.term = Q₁.beta i₁.castSucc :=
      congrArg Q₁.beta (Fin.ext (by simp [T₁, coVTake, i₁, Fin.val_last]))
    have hT₂_term : T₂.term = Q₂.beta i₂.castSucc :=
      congrArg Q₂.beta (Fin.ext (by simp [T₂, coVTake, i₂, Fin.val_last]))
    have hfac1 : Q₁.beta i₁.castSucc ⊆ Q₁.tau i₁ := (Q₁.facet i₁).subset
    have hfac2 : Q₂.beta i₂.castSucc ⊆ Q₁.tau i₁ := hτeq ▸ (Q₂.facet i₂).subset
    have hne1 : Q₁.beta i₁.castSucc ≠ Q₁.term := by
      rw [FormanVectorField.CoVTrajectory.term_def, ← hs1]; exact Q₁.ne_step i₁
    have hne2 : Q₂.beta i₂.castSucc ≠ Q₁.term := by
      rw [ht, FormanVectorField.CoVTrajectory.term_def, ← hs2]; exact Q₂.ne_step i₂
    have hterm_eq : Q₁.beta i₁.castSucc = Q₂.beta i₂.castSucc :=
      eq_of_subset_pair_ne (Q₁.tau_mem i₁).2 (Q₁.beta_mem _).2 (Q₁.beta_mem _).2
        (Q₂.beta_mem _).2 (V.ssubset_of_mem hp1).subset hfac1 hfac2 hne1 hne2
    have hTeq : T₁ = T₂ := ih T₁ T₂ rfl hi1 hi2
      (hT₁_term.trans (hterm_eq.trans hT₂_term.symm))
    have hnm : n = m := congrArg FormanVectorField.CoVTrajectory.len hTeq
    have hlen : Q₁.len = Q₂.len := by omega
    refine FormanVectorField.CoVTrajectory.ext hlen fun j ↦ ?_
    let getBeta (Q : V.CoVTrajectory 0) (k : ℕ) : Finset ι :=
      if hk : k < Q.len + 1 then Q.beta ⟨k, hk⟩ else ∅
    have hget : ∀ k, getBeta T₁ k = getBeta T₂ k := fun k ↦ congrArg (fun Q ↦ getBeta Q k) hTeq
    by_cases hj : (j : ℕ) ≤ n
    · have hj1 : (j : ℕ) < T₁.len + 1 := by simp [T₁, coVTake]; omega
      have hj2 : (j : ℕ) < T₂.len + 1 := by simp [T₂, coVTake]; omega
      have hjb := hget j
      simp only [getBeta, hj1, ↓reduceDIte, hj2] at hjb
      exact hjb
    · have hjlast : (j : ℕ) = Q₁.len := by have := j.isLt; omega
      have hj1 : j = Fin.last Q₁.len := Fin.ext hjlast
      have hj2 : j.cast (by rw [hlen]) = Fin.last Q₂.len := Fin.ext (by simp [hjlast, hlen])
      calc Q₁.beta j = Q₁.beta (Fin.last Q₁.len) := congrArg Q₁.beta hj1
        _ = Q₁.term := Q₁.term_def.symm
        _ = Q₂.term := ht
        _ = Q₂.beta (Fin.last Q₂.len) := Q₂.term_def
        _ = Q₂.beta (j.cast _) := (congrArg Q₂.beta hj2).symm

/-- **Lemma (`L4.9`, existence & uniqueness)**: for any finite simplicial complex `K` of
dimension `d ≥ 1` equipped with a gradient discrete vector field `V` having only two critical
simplices `v` (`dim 0`) and `τ` (`dim d`), there is a unique co-`V`-trajectory from `v` to every
`0`-simplex `u ∈ K`. -/
theorem existsUnique_coVTrajectory_zero {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.FormanVectorField} {d : ℕ} (hd : 1 ≤ d)
    (hgrad : V.IsGradient) (hfin : K.faces.Finite)
    {v τ : Finset ι} (hτc : τ.card = d + 1)
    (hcrit : ∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ)
    {u : Finset ι} (huK : u ∈ K) (huc : u.card = 1) :
    ∃! Q : V.CoVTrajectory 0, Q.init = v ∧ Q.term = u := by
  classical
  have hex_fuel : ∀ n : ℕ,
      (∃ Q : V.CoVTrajectory 0, Q.init = v ∧ Q.term = u) ∨
      (∃ R : V.CoVTrajectory 0, R.len = n ∧ R.term = u) := by
    intro n
    induction n with
    | zero => exact Or.inr ⟨FormanVectorField.CoVTrajectory.refl V huK huc, rfl, rfl⟩
    | succ n ih =>
      rcases ih with hQ | ⟨R, hRlen, hRterm⟩
      · exact Or.inl hQ
      · by_cases hwv : R.init = v
        · exact Or.inl ⟨R, hwv, hRterm⟩
        · obtain ⟨e, w', hpair, hw'K, hw'c, hfac, hne⟩ :=
            exists_other_vertex_of_paired hd hτc hcrit (R.beta_mem 0).1 (R.beta_mem 0).2 hwv
          refine Or.inr ⟨coVCons R hw'K hw'c (V.upper_mem hpair)
            (by have := V.card_add_one_of_mem hpair; have := (R.beta_mem 0).2; omega)
            hpair hfac hne, ?_, ?_⟩
          · simp [coVCons, hRlen]
          · rw [FormanVectorField.CoVTrajectory.term_def]
            change Fin.cases w' R.beta (Fin.last (R.len + 1)) = u
            rw [← Fin.succ_last, Fin.cases_succ, ← R.term_def, hRterm]
  have hex : ∃ Q : V.CoVTrajectory 0, Q.init = v ∧ Q.term = u := by
    rcases hex_fuel hfin.toFinset.card with hQ | ⟨R, hRlen, _⟩
    · exact hQ
    · exfalso
      have hcard := Fintype.card_le_of_injective
        (fun i : Fin (R.len + 1) ↦ (⟨R.beta i, hfin.mem_toFinset.mpr (R.beta_mem i).1⟩ :
          hfin.toFinset))
        (fun i j hij ↦ hgrad.co_beta_injective R (congrArg Subtype.val hij))
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
  obtain ⟨Q₀, hQ₀⟩ := hex
  exact ⟨Q₀, hQ₀, fun Q ⟨hi, ht⟩ ↦
    coVTraj_unique_by_len hgrad v Q.len Q Q₀ rfl hi hQ₀.1 (ht.trans hQ₀.2.symm)⟩

/-- **Lemma (`L4.9`, weight identity)**: every `0`-dimensional co-`V`-trajectory has weight `1`. -/
theorem coVTrajectory_zero_weight_eq_one {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (Q : V.CoVTrajectory 0) :
    Q.weight ℤ = 1 := by
  change (∏ i : Fin Q.len,
    (-K.incidence ℤ (Q.tau i) (Q.beta i.castSucc) *
      K.incidence ℤ (Q.tau i) (Q.beta i.succ))) = 1
  refine Finset.prod_eq_one fun i _ ↦ ?_
  let cτ : K.RealizationCell 1 := ⟨⟨Q.tau i, (Q.tau_mem i).1⟩, (Q.tau_mem i).2⟩
  let cb₀ : K.RealizationCell 0 := ⟨⟨Q.beta i.castSucc, (Q.beta_mem _).1⟩, (Q.beta_mem _).2⟩
  let cb₁ : K.RealizationCell 0 := ⟨⟨Q.beta i.succ, (Q.beta_mem _).1⟩, (Q.beta_mem _).2⟩
  obtain ⟨j₀, hj₀⟩ := (cτ.exists_face_eq_iff_subset cb₀).mpr (Q.facet i).subset
  obtain ⟨j₁, hj₁⟩ := (cτ.exists_face_eq_iff_subset cb₁).mpr (V.ssubset_of_mem (Q.paired i)).subset
  have hjne : j₀ ≠ j₁ := fun h ↦ Q.ne_step i (congrArg (fun c : K.RealizationCell 0 ↦ c.1.1)
    (hj₀.symm.trans ((congrArg cτ.face h).trans hj₁)))
  have hinc₀ : K.incidence ℤ (Q.tau i) (Q.beta i.castSucc) = (-1 : ℤ) ^ (j₀ : ℕ) := by
    change K.incidence ℤ cτ.1.1 cb₀.1.1 = _
    rw [K.incidence_eq_boundaryCell ℤ cτ cb₀, ← hj₀,
      OrderedSimplicialChain.boundaryCell_apply_face]
  have hinc₁ : K.incidence ℤ (Q.tau i) (Q.beta i.succ) = (-1 : ℤ) ^ (j₁ : ℕ) := by
    change K.incidence ℤ cτ.1.1 cb₁.1.1 = _
    rw [K.incidence_eq_boundaryCell ℤ cτ cb₁, ← hj₁,
      OrderedSimplicialChain.boundaryCell_apply_face]
  rw [hinc₀, hinc₁]
  fin_cases j₀ <;> fin_cases j₁ <;> simp at hjne ⊢

/-- **Corollary (`C4.8`)**: on a finite simplicial complex `K` of dimension `d ≥ 1` with gradient
field `V` having only two critical simplices `v` (`dim 0`) and `τ` (`dim d`), the `0`-dimensional
co-critical chain `v⃖^(V)` has coefficient `1` at every `0`-cell `cu`. -/
theorem innerProd_coCriticalChain_zero_single {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.faces.Finite)
    {v τ : Finset ι} (hτc : τ.card = d + 1)
    (hcrit : ∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ)
    (cu : K.RealizationCell 0) :
    FormanVectorField.innerProd ℤ
      (V.coCriticalChain hgrad hfin ℤ 0 v) (Finsupp.single cu 1) = 1 := by
  classical
  have hfin_traj : Finite (V.CoVTrajectory 0) := hgrad.finite_coVTrajectory hfin 0
  let _ : Fintype (V.CoVTrajectory 0) := Fintype.ofFinite _
  rw [FormanVectorField.innerProd_single_right, mul_one]
  obtain ⟨Q₀, ⟨hQ₀i, hQ₀t⟩, hQ₀u⟩ :=
    existsUnique_coVTrajectory_zero hd hgrad hfin hτc hcrit cu.1.2 cu.2
  change (∑ Q : V.CoVTrajectory 0 with Q.init = v,
    Q.weight ℤ • Finsupp.single Q.termCell (1 : ℤ)) cu = 1
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single Q₀]
  · have htc : Q₀.termCell = cu := AbstractSimplicialComplex.RealizationCell.ext hQ₀t
    rw [htc, coVTrajectory_zero_weight_eq_one Q₀, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro Q hQ hne
    rw [Finset.mem_filter] at hQ
    have hcne : Q.termCell ≠ cu := fun htc ↦ hne (hQ₀u Q ⟨hQ.2, congrArg (fun c ↦ c.1.1) htc⟩)
    simp [hcne]
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ Q₀, hQ₀i⟩)).elim

private theorem innerProd_coCriticalChain_criticalChain_eq_one {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.faces.Finite)
    {q : ℕ} {σ : K.RealizationCell q} (hσ : V.IsCritical σ.1.1) :
    FormanVectorField.innerProd ℤ
      (V.coCriticalChain hgrad hfin ℤ q σ.1.1)
      (V.criticalChain hgrad hfin ℤ q σ.1.1) = 1 := by
  classical
  rw [← morseBasis_repr_critical_int hgrad hfin hσ]
  have hBc : V.morseBasis hgrad hfin ℤ q σ = V.criticalChain hgrad hfin ℤ q σ.1.1 := by
    simp [FormanVectorField.morseBasis_apply, hσ]
  change ((V.morseBasis hgrad hfin ℤ q).repr (V.criticalChain hgrad hfin ℤ q σ.1.1)) σ = 1
  rw [← hBc, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- **Lemma (`l4.9`)**: every `ℤ_p`-combinatorial `d`-sphere with prime `p > 2` has odd dimension
`d`. Holds for all `d : ℕ`. -/
theorem odd_dim_of_isZpCombinatorialSphere {ι : Type*}
    {p : ℕ} {K : AbstractSimplicialComplex ι} {d : ℕ}
    [MulAction (Multiplicative (ZMod p)) ι]
    (hZp : IsZpCombinatorialSphere p K d) (hp2 : 2 < p) : Odd d := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨hp, hact, htriv, hS⟩ := isZpCombinatorialSphere_iff.mp hZp
  obtain ⟨V, hgrad, v, τ, hvc, hτc, hne, hcrit⟩ := (isFormanSphere_iff.mp hS).2.2.2
  have hvK : v ∈ K := ((hcrit v).mpr (Or.inl rfl)).1
  have hτK : τ ∈ K := ((hcrit τ).mpr (Or.inr rfl)).1
  have hlhs_dvd :
      (p : ℤ) ∣ ∑ q ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ q * LinearMap.trace ℤ (OrderedSimplicialChain K ℤ q) LinearMap.id :=
    Finset.dvd_sum fun q _ ↦ dvd_mul_of_dvd_right
      (equivariant_chainMap_trace_dvd hp htriv hS.finite_faces q LinearMap.id fun _ ↦ rfl) _
  have hhopf := combinatorial_hopf_trace_formula_int hgrad hS.finite_faces d
    (fun σ hσ ↦ hS.isPure.card_le hσ) (fun _ ↦ LinearMap.id) (fun _ ↦ rfl)
  rw [hhopf] at hlhs_dvd
  have hfin_cell : ∀ q, Finite (K.RealizationCell q) :=
    fun q ↦ FormanVectorField.finite_realizationCell_of_finite hS.finite_faces q
  have hrhs_eq :
      (∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q *
        ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.1.1},
          FormanVectorField.innerProd ℤ (V.coCriticalChain hgrad hS.finite_faces ℤ q σ.1.1.1)
            (LinearMap.id (R := ℤ) (V.criticalChain hgrad hS.finite_faces ℤ q σ.1.1.1))) =
        (-1 : ℤ) ^ d + 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, one_add_one_eq_two]
      let cv : K.RealizationCell 0 := ⟨⟨v, hvK⟩, hvc⟩
      let cτ : K.RealizationCell 0 := ⟨⟨τ, hτK⟩, hτc⟩
      have hcne : (⟨cv, (hcrit v).mpr (Or.inl rfl)⟩ :
          {c : K.RealizationCell 0 // V.IsCritical c.1.1}) ≠
          ⟨cτ, (hcrit τ).mpr (Or.inr rfl)⟩ :=
        fun h ↦ hne (congrArg (fun x ↦ x.1.1.1) h)
      have hterm : ∀ σ : {c : K.RealizationCell 0 // V.IsCritical c.1.1},
          FormanVectorField.innerProd ℤ (V.coCriticalChain hgrad hS.finite_faces ℤ 0 σ.1.1.1)
            (LinearMap.id (R := ℤ) (V.criticalChain hgrad hS.finite_faces ℤ 0 σ.1.1.1)) =
            1 := fun σ ↦ by
        rw [LinearMap.id_apply]
        exact innerProd_coCriticalChain_criticalChain_eq_one hgrad hS.finite_faces σ.2
      simp_rw [hterm]
      let _ : Finite (K.RealizationCell 0) := hfin_cell 0
      let _ : Fintype {c : K.RealizationCell 0 // V.IsCritical c.1.1} := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype]
      have huniv :
          (Finset.univ : Finset {c : K.RealizationCell 0 // V.IsCritical c.1.1}) =
            {⟨cv, (hcrit v).mpr (Or.inl rfl)⟩, ⟨cτ, (hcrit τ).mpr (Or.inr rfl)⟩} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases (hcrit x.1.1.1).mp x.2 with hx | hx
        · exact Or.inl (Subtype.ext (AbstractSimplicialComplex.RealizationCell.ext hx))
        · exact Or.inr (Subtype.ext (AbstractSimplicialComplex.RealizationCell.ext hx))
      rw [huniv, Finset.sum_pair hcne]
      norm_num
    · have hzero_other : ∀ q ∈ Finset.range (d + 1), q ≠ 0 → q ≠ d →
          (-1 : ℤ) ^ q *
            ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.1.1},
              FormanVectorField.innerProd ℤ
                (V.coCriticalChain hgrad hS.finite_faces ℤ q σ.1.1.1)
                (LinearMap.id (R := ℤ)
                  (V.criticalChain hgrad hS.finite_faces ℤ q σ.1.1.1)) = 0 := by
        intro q _ hq0 hqd
        have hempty : IsEmpty {c : K.RealizationCell q // V.IsCritical c.1.1} := ⟨fun σ ↦ by
          rcases (hcrit σ.1.1.1).mp σ.2 with hσv | hστ
          · have hc := σ.1.2; rw [hσv, hvc] at hc; omega
          · have hc := σ.1.2; rw [hστ, hτc] at hc; omega⟩
        rw [finsum_of_isEmpty, mul_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos d)),
        Finset.sum_eq_single d
          (fun q hq hqd ↦ hzero_other q (Finset.mem_of_mem_erase hq)
            (Finset.ne_of_mem_erase hq) hqd)
          (fun hnot ↦ (hnot (Finset.mem_erase.mpr
            ⟨Nat.ne_of_gt hd, Finset.mem_range.mpr (Nat.lt_succ_self d)⟩)).elim)]
      have h0 :
          (∑ᶠ σ : {c : K.RealizationCell 0 // V.IsCritical c.1.1},
            FormanVectorField.innerProd ℤ
              (V.coCriticalChain hgrad hS.finite_faces ℤ 0 σ.1.1.1)
              (LinearMap.id (R := ℤ) (V.criticalChain hgrad hS.finite_faces ℤ 0 σ.1.1.1))) =
            1 := by
        let cv : K.RealizationCell 0 := ⟨⟨v, hvK⟩, hvc⟩
        let huniq : Unique {c : K.RealizationCell 0 // V.IsCritical c.1.1} :=
          { default := ⟨cv, (hcrit v).mpr (Or.inl rfl)⟩
            uniq := fun σ ↦ Subtype.ext (AbstractSimplicialComplex.RealizationCell.ext (by
              rcases (hcrit σ.1.1.1).mp σ.2 with hσv | hστ
              · exact hσv
              · have hc := σ.1.2; rw [hστ, hτc] at hc; omega)) }
        rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, LinearMap.id_apply]
        exact innerProd_coCriticalChain_criticalChain_eq_one hgrad hS.finite_faces
          ((hcrit v).mpr (Or.inl rfl))
      have hd_term :
          (∑ᶠ σ : {c : K.RealizationCell d // V.IsCritical c.1.1},
            FormanVectorField.innerProd ℤ
              (V.coCriticalChain hgrad hS.finite_faces ℤ d σ.1.1.1)
              (LinearMap.id (R := ℤ) (V.criticalChain hgrad hS.finite_faces ℤ d σ.1.1.1))) =
            1 := by
        let cτ : K.RealizationCell d := ⟨⟨τ, hτK⟩, hτc⟩
        let huniq : Unique {c : K.RealizationCell d // V.IsCritical c.1.1} :=
          { default := ⟨cτ, (hcrit τ).mpr (Or.inr rfl)⟩
            uniq := fun σ ↦ Subtype.ext (AbstractSimplicialComplex.RealizationCell.ext (by
              rcases (hcrit σ.1.1.1).mp σ.2 with hσv | hστ
              · have hc := σ.1.2; rw [hσv, hvc] at hc; omega
              · exact hστ)) }
        rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, LinearMap.id_apply]
        exact innerProd_coCriticalChain_criticalChain_eq_one hgrad hS.finite_faces
          ((hcrit τ).mpr (Or.inr rfl))
      rw [h0, hd_term, pow_zero, one_mul, mul_one, add_comm]
  rw [hrhs_eq] at hlhs_dvd
  by_contra hnot_odd
  rw [← Nat.not_even_iff_odd, not_not] at hnot_odd
  have hneg : (-1 : ℤ) ^ d = 1 := Even.neg_one_pow hnot_odd
  rw [hneg, one_add_one_eq_two] at hlhs_dvd
  have hle := Int.le_of_dvd (by decide) hlhs_dvd
  omega

end CoTrajectoriesAndParity

section Theorem17

private theorem subdivisionChainEndo_equivariant {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G] (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    (hf :
      let _ : MulAction G (AbstractSimplicialComplex.iterBdVertex ι K k) :=
        AbstractSimplicialComplex.iterBdMulAction K G k;
      IsEquivariantSimplicialMap f G)
    (g : G) (q : ℕ) :
    let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdLinearOrder K k;
    let _ : MulAction G (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdMulAction K G k;
    have _ : (AbstractSimplicialComplex.iterBd K k).IsSimplicialAction G :=
      AbstractSimplicialComplex.isSimplicialAction_iterBd K G k;
    subdivisionChainEndo K k f q ∘ₗ
        OrderedSimplicialChain.map ℤ ((AbstractSimplicialComplex.iterBd K k).smulSimplicialMap g)
          q =
      OrderedSimplicialChain.map ℤ ((AbstractSimplicialComplex.iterBd K k).smulSimplicialMap g) q ∘ₗ
        subdivisionChainEndo K k f q := by
  intro _ _ _
  let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdLinearOrder K k
  let _ : MulAction G (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdMulAction K G k
  have _ : (AbstractSimplicialComplex.iterBd K k).IsSimplicialAction G :=
    AbstractSimplicialComplex.isSimplicialAction_iterBd K G k
  let B := AbstractSimplicialComplex.iterBd K k
  have hcomp : f.comp (B.smulSimplicialMap g) = (K.smulSimplicialMap g).comp f := by
    apply DFunLike.ext; intro v
    rw [SimplicialMap.coe_comp, SimplicialMap.coe_comp, Function.comp_apply,
      Function.comp_apply, AbstractSimplicialComplex.smulSimplicialMap_apply,
      AbstractSimplicialComplex.smulSimplicialMap_apply]
    exact (isEquivariantSimplicialMap_iff.mp hf) g v
  have hmap_comm :
      OrderedSimplicialChain.map ℤ f q ∘ₗ
          OrderedSimplicialChain.map ℤ (B.smulSimplicialMap g) q =
        OrderedSimplicialChain.map ℤ (K.smulSimplicialMap g) q ∘ₗ
          OrderedSimplicialChain.map ℤ f q := by
    rw [← OrderedSimplicialChain.map_comp, ← OrderedSimplicialChain.map_comp, hcomp]
  have hsd :
      AbstractSimplicialComplex.iterSdMap K ℤ k q ∘ₗ
          OrderedSimplicialChain.map ℤ (K.smulSimplicialMap g) q =
        OrderedSimplicialChain.map ℤ (B.smulSimplicialMap g) q ∘ₗ
          AbstractSimplicialComplex.iterSdMap K ℤ k q := by
    have hsd0 :
        AbstractSimplicialComplex.iterSdMap K ℤ k q ∘ₗ
            OrderedSimplicialChain.map ℤ (K.smulSimplicialMap g) q =
          OrderedSimplicialChain.map ℤ
              (AbstractSimplicialComplex.simplicialMapCast
                (d₁ := AbstractSimplicialComplex.iterBdDecidableEq K k)
                (d₂ := LinearOrder.toDecidableEq)
                (@AbstractSimplicialComplex.smulSimplicialMap _
                  (AbstractSimplicialComplex.iterBdDecidableEq K k) B _ _ _ g _)) q ∘ₗ
            AbstractSimplicialComplex.iterSdMap K ℤ k q :=
      AbstractSimplicialComplex.iterSdMap_smul K ℤ g k q
    have hcast :
        OrderedSimplicialChain.map ℤ
            (AbstractSimplicialComplex.simplicialMapCast
              (d₁ := AbstractSimplicialComplex.iterBdDecidableEq K k)
              (d₂ := LinearOrder.toDecidableEq)
              (@AbstractSimplicialComplex.smulSimplicialMap _
                (AbstractSimplicialComplex.iterBdDecidableEq K k) B _ _ _ g _)) q =
          OrderedSimplicialChain.map ℤ (B.smulSimplicialMap g) q := by
      congr 1
    exact hsd0.trans (congrArg (· ∘ₗ AbstractSimplicialComplex.iterSdMap K ℤ k q) hcast)
  rw [subdivisionChainEndo_def, LinearMap.comp_assoc, hmap_comm, ← LinearMap.comp_assoc, hsd,
    LinearMap.comp_assoc]

private theorem iterSdMap_zero_vertex {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) (a : ι) :
    let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdLinearOrder K k;
    ∃ w : AbstractSimplicialComplex.iterBdVertex ι K k,
      AbstractSimplicialComplex.iterSdMap K ℤ k 0
          (Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K a) 1) =
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex
          (AbstractSimplicialComplex.iterBd K k) w) 1 := by
  induction k with
  | zero => exact ⟨a, rfl⟩
  | succ k ih =>
    let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdLinearOrder K k
    let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K (k + 1)) :=
      AbstractSimplicialComplex.iterBdLinearOrder K (k + 1)
    obtain ⟨w, hw⟩ := ih
    refine ⟨⟨{w}, (AbstractSimplicialComplex.iterBd K k).singleton_mem w⟩, ?_⟩
    rw [AbstractSimplicialComplex.iterSdMap_succ, LinearMap.comp_apply, hw,
      AbstractSimplicialComplex.sdMap_vertex]

private theorem map_zero_vertex {α β : Type*} [LinearOrder α] [LinearOrder β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (a : α) :
    OrderedSimplicialChain.map ℤ f 0
        (Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K a) 1) =
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex L (f a)) 1 := by
  rw [OrderedSimplicialChain.map_single, one_smul]
  have heq : f ∘ (AbstractSimplicialComplex.RealizationCell.vertex K a).vertexEmbedding =
      (AbstractSimplicialComplex.RealizationCell.vertex L (f a)).vertexEmbedding := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp [AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex]
  rw [heq, OrderedSimplicialChain.tupleChain_vertexEmbedding]

/-- **Theorem (`t1.7`)**: for any `ℤ_p`-combinatorial `d`-sphere `K` (`1 ≤ d`), any `k : ℕ`, and
any `Multiplicative (ZMod p)`-equivariant simplicial map `f : Bd^k K → K`,
`combinatorialDegree hd (isZpCombinatorialSphere_iff.mp hZp).2.2.2 k f ≡ 1 [ZMOD p]`. -/
theorem combinatorialDegree_equivariant_modEq {ι : Type*} [LinearOrder ι]
    {p : ℕ} {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    [MulAction (Multiplicative (ZMod p)) ι]
    (hZp : IsZpCombinatorialSphere p K d) (k : ℕ)
    (f : SimplicialMap (AbstractSimplicialComplex.iterBd K k).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
    (hf :
      have _ : K.IsSimplicialAction (Multiplicative (ZMod p)) :=
        (isZpCombinatorialSphere_iff.mp hZp).2.1;
      let _ : MulAction (Multiplicative (ZMod p))
            (AbstractSimplicialComplex.iterBdVertex ι K k) :=
        AbstractSimplicialComplex.iterBdMulAction K (Multiplicative (ZMod p)) k;
      IsEquivariantSimplicialMap f (Multiplicative (ZMod p))) :
    combinatorialDegree hd (isZpCombinatorialSphere_iff.mp hZp).2.2.2 k f ≡ 1 [ZMOD p] := by
  classical
  obtain ⟨hp, hact, htriv, hS⟩ := isZpCombinatorialSphere_iff.mp hZp
  have _ : K.IsSimplicialAction (Multiplicative (ZMod p)) := hact
  let _ : LinearOrder (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdLinearOrder K k
  let _ : MulAction (Multiplicative (ZMod p)) (AbstractSimplicialComplex.iterBdVertex ι K k) :=
    AbstractSimplicialComplex.iterBdMulAction K (Multiplicative (ZMod p)) k
  let B := AbstractSimplicialComplex.iterBd K k
  have hBact : B.IsSimplicialAction (Multiplicative (ZMod p)) :=
    AbstractSimplicialComplex.isSimplicialAction_iterBd K (Multiplicative (ZMod p)) k
  have hBtriv : HasTrivialSimplexStabilizers B (Multiplicative (ZMod p)) := htriv.iterBd k
  have hBS : IsFormanSphere B d := hS.iterBd k
  obtain ⟨V, hgrad, v, τ, hvc, hτc, hne, hcrit⟩ := (isFormanSphere_iff.mp hBS).2.2.2
  have hvK : v ∈ B := ((hcrit v).mpr (Or.inl rfl)).1
  have hτK : τ ∈ B := ((hcrit τ).mpr (Or.inr rfl)).1
  have hlhs_dvd :
      (p : ℤ) ∣ ∑ q ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ q *
          LinearMap.trace ℤ (OrderedSimplicialChain B ℤ q) (subdivisionChainEndo K k f q) :=
    Finset.dvd_sum fun q _ ↦ dvd_mul_of_dvd_right
      (equivariant_chainMap_trace_dvd hp hBtriv hBS.finite_faces q
        (subdivisionChainEndo K k f q) fun g ↦
          subdivisionChainEndo_equivariant k f hf g q) _
  have hhopf := combinatorial_hopf_trace_formula_int hgrad hBS.finite_faces d
    (fun σ hσ ↦ hBS.isPure.card_le hσ) (subdivisionChainEndo K k f)
    (subdivisionChainEndo_comm K k f)
  rw [hhopf] at hlhs_dvd
  have hzero_other : ∀ q ∈ Finset.range (d + 1), q ≠ 0 → q ≠ d →
      (-1 : ℤ) ^ q *
        ∑ᶠ σ : {c : B.RealizationCell q // V.IsCritical c.1.1},
          FormanVectorField.innerProd ℤ
            (V.coCriticalChain hgrad hBS.finite_faces ℤ q σ.1.1.1)
            (subdivisionChainEndo K k f q
              (V.criticalChain hgrad hBS.finite_faces ℤ q σ.1.1.1)) = 0 := by
    intro q _ hq0 hqd
    have hempty : IsEmpty {c : B.RealizationCell q // V.IsCritical c.1.1} := ⟨fun σ ↦ by
      rcases (hcrit σ.1.1.1).mp σ.2 with hσv | hστ
      · have hc := σ.1.2; rw [hσv, hvc] at hc; omega
      · have hc := σ.1.2; rw [hστ, hτc] at hc; omega⟩
    rw [finsum_of_isEmpty, mul_zero]
  have hsplit :
      (∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q *
        ∑ᶠ σ : {c : B.RealizationCell q // V.IsCritical c.1.1},
          FormanVectorField.innerProd ℤ
            (V.coCriticalChain hgrad hBS.finite_faces ℤ q σ.1.1.1)
            (subdivisionChainEndo K k f q
              (V.criticalChain hgrad hBS.finite_faces ℤ q σ.1.1.1))) =
        (-1 : ℤ) ^ d * combinatorialDegree hd hS k f + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos d)),
      Finset.sum_eq_single d
        (fun q hq hqd ↦ hzero_other q (Finset.mem_of_mem_erase hq)
          (Finset.ne_of_mem_erase hq) hqd)
        (fun hnot ↦ (hnot (Finset.mem_erase.mpr
          ⟨Nat.ne_of_gt hd, Finset.mem_range.mpr (Nat.lt_succ_self d)⟩)).elim)]
    have hd_sum :
        (∑ᶠ σ : {c : B.RealizationCell d // V.IsCritical c.1.1},
          FormanVectorField.innerProd ℤ
            (V.coCriticalChain hgrad hBS.finite_faces ℤ d σ.1.1.1)
            (subdivisionChainEndo K k f d
              (V.criticalChain hgrad hBS.finite_faces ℤ d σ.1.1.1))) =
          combinatorialDegree hd hS k f := by
      let cτ : B.RealizationCell d := ⟨⟨τ, hτK⟩, hτc⟩
      have _ : Finite (B.RealizationCell d) :=
        FormanVectorField.finite_realizationCell_of_finite hBS.finite_faces d
      let huniq : Unique {c : B.RealizationCell d // V.IsCritical c.1.1} :=
        { default := ⟨cτ, (hcrit τ).mpr (Or.inr rfl)⟩
          uniq := fun σ ↦ Subtype.ext (AbstractSimplicialComplex.RealizationCell.ext (by
            rcases (hcrit σ.1.1.1).mp σ.2 with hσv | hστ
            · have hc := σ.1.2; rw [hσv, hvc] at hc; omega
            · exact hστ)) }
      rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]
      change FormanVectorField.innerProd ℤ
          (V.coCriticalChain hgrad hBS.finite_faces ℤ d τ)
          (subdivisionChainEndo K k f d (V.criticalChain hgrad hBS.finite_faces ℤ d τ)) =
        combinatorialDegree hd hS k f
      rw [combinatorialDegree_apply_criticalChain hd hS k f hgrad hBS.finite_faces hvc hτc hne
          hcrit,
        FormanVectorField.innerProd_smul_right,
        innerProd_coCriticalChain_criticalChain_eq_one hgrad hBS.finite_faces (σ := cτ)
          ((hcrit τ).mpr (Or.inr rfl)), mul_one]
    have h0_sum :
        (∑ᶠ σ : {c : B.RealizationCell 0 // V.IsCritical c.1.1},
          FormanVectorField.innerProd ℤ
            (V.coCriticalChain hgrad hBS.finite_faces ℤ 0 σ.1.1.1)
            (subdivisionChainEndo K k f 0
              (V.criticalChain hgrad hBS.finite_faces ℤ 0 σ.1.1.1))) = 1 := by
      let cv : B.RealizationCell 0 := ⟨⟨v, hvK⟩, hvc⟩
      have _ : Finite (B.RealizationCell 0) :=
        FormanVectorField.finite_realizationCell_of_finite hBS.finite_faces 0
      let huniq : Unique {c : B.RealizationCell 0 // V.IsCritical c.1.1} :=
        { default := ⟨cv, (hcrit v).mpr (Or.inl rfl)⟩
          uniq := fun σ ↦ Subtype.ext (AbstractSimplicialComplex.RealizationCell.ext (by
            rcases (hcrit σ.1.1.1).mp σ.2 with hσv | hστ
            · exact hσv
            · have hc := σ.1.2; rw [hστ, hτc] at hc; omega)) }
      rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hvc
      have hcrit0 : V.criticalChain hgrad hBS.finite_faces ℤ 0 v =
          Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex B a) 1 := by
        have hfin_traj : Finite (V.VTrajectory 0) := hgrad.finite_vTrajectory hBS.finite_faces 0
        let _ : Fintype (V.VTrajectory 0) := Fintype.ofFinite _
        let P₀ : V.VTrajectory 0 := FormanVectorField.VTrajectory.refl V hvK hvc
        change (∑ P : V.VTrajectory 0 with P.init = v,
          P.weight ℤ • Finsupp.single P.termCell 1) = _
        rw [Finset.sum_eq_single P₀]
        · rw [FormanVectorField.VTrajectory.weight_refl rfl ℤ, one_smul]
          exact congrArg (fun c ↦ Finsupp.single c (1 : ℤ))
            (AbstractSimplicialComplex.RealizationCell.ext
              (ha.trans (AbstractSimplicialComplex.RealizationCell.vertex_val B a).symm))
        · intro P hP hPne
          exfalso
          rw [Finset.mem_filter] at hP
          have hlen0 : P.len = 0 := by
            by_contra hnz
            have hα := P.alpha_mem ⟨0, Nat.pos_of_ne_zero hnz⟩
            have hαne := (B.isRelLowerSet_faces hα.1).1
            have hposc := Finset.card_pos.mpr hαne
            omega
          apply hPne
          refine FormanVectorField.VTrajectory.ext hlen0 fun i ↦ ?_
          have hi0 : i = 0 := Fin.ext (by omega)
          subst hi0
          exact hP.2
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, rfl⟩)).elim
      change FormanVectorField.innerProd ℤ
          (V.coCriticalChain hgrad hBS.finite_faces ℤ 0 v)
          (subdivisionChainEndo K k f 0 (V.criticalChain hgrad hBS.finite_faces ℤ 0 v)) = 1
      rw [hcrit0, subdivisionChainEndo_apply, map_zero_vertex f a]
      obtain ⟨w, hw⟩ := iterSdMap_zero_vertex K k (f a)
      rw [hw]
      exact innerProd_coCriticalChain_zero_single hd hgrad hBS.finite_faces hτc hcrit
        (AbstractSimplicialComplex.RealizationCell.vertex B w)
    rw [hd_sum, h0_sum, pow_zero, one_mul, add_comm]
  rw [hsplit] at hlhs_dvd
  rcases eq_or_lt_of_le hp.two_le with rfl | hp2
  · rw [Int.modEq_iff_dvd]
    rcases neg_one_pow_eq_or ℤ d with hpow | hpow
    · rw [hpow, one_mul] at hlhs_dvd
      have hsub : (1 : ℤ) - combinatorialDegree hd hS k f =
          2 - (combinatorialDegree hd hS k f + 1) := by ring
      rw [hsub]
      exact dvd_sub (dvd_refl _) hlhs_dvd
    · rw [hpow, neg_one_mul] at hlhs_dvd
      simpa [sub_eq_add_neg, add_comm] using hlhs_dvd
  · have hodd : Odd d := odd_dim_of_isZpCombinatorialSphere hZp hp2
    rw [hodd.neg_one_pow, neg_one_mul] at hlhs_dvd
    rw [Int.modEq_iff_dvd]
    simpa [sub_eq_add_neg, add_comm] using hlhs_dvd

end Theorem17

end Papers.arxiv_2511_10319
