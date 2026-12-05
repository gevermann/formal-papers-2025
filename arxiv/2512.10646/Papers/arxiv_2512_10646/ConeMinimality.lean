module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10646.Chapeau
public import Papers.arxiv_2512_10646.OrderIdeal
public import Papers.arxiv_2512_10646.WeakAlgDual

/-!
# Minimal Invariant Cones and Extremal Ray Eigenfunctionals

This module develops the Zorn-minimal `S*`-invariant closed cone infrastructure used in Monod's
proof of the countable commutative semigroup eigenfunctional theorem:
dual orbit operators `dualOrbitOp`, the normalization-boundedness condition `HasDagger`,
invariant closed cones `IsInvClosedCone`, existence of a minimal cone `C₁` via Zorn's lemma and
compactness of slices (`exists_minimal_invClosedCone`), closedness of `(Id + T*) C₁`, and the
extremal ray eigenfunctional characterization (`extremeRay_eigenfunctional`).

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `dualOrbitOp`, `dualOrbitOp_mem_positiveCone`: dual transpose `T*` on
  `WeakAlgDual (semigroupOrbitIdeal S v)` and its preservation of `WeakAlgDual.positiveCone`.
* `HasDagger`, `hasDagger_of_bddAbove`: the slice normalization-and-boundedness condition
  `(\dagger)` on subcones of `WeakAlgDual (semigroupOrbitIdeal S v)`.
* `IsInvClosedCone`, `exists_minimal_invClosedCone`: Zorn's lemma existence of a minimal weak-*
  closed `S*`-invariant subcone `C₁` satisfying `HasDagger`.
* `extremeRay_eigenfunctional`: every extremal ray generator `J` of a minimal cone `C₁` satisfies
  `J v ≠ 0` and acts as a joint eigenfunctional of `adjoinOne S` on `semigroupOrbitIdeal S v`.

## References

* N. Monod, *Eigenfunctionals for positive operators*, `arXiv:2512.10646v5`,
  `eigenform_final.tex`, Section 2 (`\label{thm:multi-KR-bis}`,
  lines 390–453).
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Filter Set
open scoped Topology

section ConeMinimality

variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V]
  [PosSMulMono ℝ V]

/-- Dual transpose on `WeakAlgDual (semigroupOrbitIdeal S v)` of the positive restriction of
`T ∈ adjoinOne S` to `semigroupOrbitIdeal S v`. -/
noncomputable def dualOrbitOp {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    {T : Module.End ℝ V} (hT : T ∈ adjoinOne S) :
    WeakAlgDual (semigroupOrbitIdeal S v) →L[ℝ] WeakAlgDual (semigroupOrbitIdeal S v) :=
  WeakAlgDual.dualMap (restrictSemigroupOrbitIdeal hpos hv hT).toLinearMap

private lemma dualOrbitOp_apply {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    {T : Module.End ℝ V} (hT : T ∈ adjoinOne S)
    (ξ : WeakAlgDual (semigroupOrbitIdeal S v)) (u : semigroupOrbitIdeal S v) :
    dualOrbitOp hpos hv hT ξ u =
      ξ (restrictSemigroupOrbitIdeal hpos hv hT u) :=
  rfl

/-- The dual orbit operator `dualOrbitOp hpos hv hT` preserves
`WeakAlgDual.positiveCone (semigroupOrbitIdeal S v)`. -/
theorem dualOrbitOp_mem_positiveCone {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    {T : Module.End ℝ V} (hT : T ∈ adjoinOne S)
    {ξ : WeakAlgDual (semigroupOrbitIdeal S v)}
    (hξ : ξ ∈ WeakAlgDual.positiveCone (semigroupOrbitIdeal S v)) :
    dualOrbitOp hpos hv hT ξ ∈ WeakAlgDual.positiveCone (semigroupOrbitIdeal S v) :=
  WeakAlgDual.dualMap_mem_positiveCone (restrictSemigroupOrbitIdeal hpos hv hT) hξ

private lemma dualOrbitOp_comm {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    {v : V} (hv : 0 ≤ v) {T₁ T₂ : Module.End ℝ V}
    (hT₁ : T₁ ∈ adjoinOne S) (hT₂ : T₂ ∈ adjoinOne S)
    (ξ : WeakAlgDual (semigroupOrbitIdeal S v)) :
    dualOrbitOp hpos hv hT₁ (dualOrbitOp hpos hv hT₂ ξ) =
      dualOrbitOp hpos hv hT₂ (dualOrbitOp hpos hv hT₁ ξ) := by
  ext u
  change ξ (restrictSemigroupOrbitIdeal hpos hv hT₂
      (restrictSemigroupOrbitIdeal hpos hv hT₁ u)) =
    ξ (restrictSemigroupOrbitIdeal hpos hv hT₁
      (restrictSemigroupOrbitIdeal hpos hv hT₂ u))
  congr 1
  ext
  change T₂ (T₁ (u : V)) = T₁ (T₂ (u : V))
  exact congrFun (congrArg DFunLike.coe (adjoinOne_comm hcomm hT₂ hT₁)) (u : V)

private lemma dualOrbitOp_mul {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    {T₁ T₂ : Module.End ℝ V} (hT₁ : T₁ ∈ adjoinOne S) (hT₂ : T₂ ∈ adjoinOne S)
    (ξ : WeakAlgDual (semigroupOrbitIdeal S v)) :
    dualOrbitOp hpos hv (adjoinOne S |>.mul_mem hT₁ hT₂) ξ =
      dualOrbitOp hpos hv hT₂ (dualOrbitOp hpos hv hT₁ ξ) := by
  ext u
  change ξ (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).mul_mem hT₁ hT₂) u) =
    ξ (restrictSemigroupOrbitIdeal hpos hv hT₁ (restrictSemigroupOrbitIdeal hpos hv hT₂ u))
  congr 1

/-- Normalization and boundedness property on a cone
`K : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))`: existence of `ξ ∈ K` with
`ξ v = 1` and `ξ (T v) ≤ 2` for all `T ∈ adjoinOne S`. -/
def HasDagger {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    (K : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))) : Prop :=
  ∃ ξ ∈ K, ξ ⟨v, mem_semigroupOrbitIdeal_self S v⟩ = 1 ∧
    ∀ T : Module.End ℝ V, (hT : T ∈ adjoinOne S) →
      ξ (restrictSemigroupOrbitIdeal hpos hv hT ⟨v, mem_semigroupOrbitIdeal_self S v⟩) ≤ 2

/-- Any `S*`-invariant subcone `K` of `WeakAlgDual (semigroupOrbitIdeal S v)` containing a
functional `ξ` with `ξ v = 1` and `T ↦ ξ (T v)` bounded above on `adjoinOne S` satisfies
`HasDagger hpos hv K`. -/
theorem hasDagger_of_bddAbove {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    {K : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))}
    (hinv : ∀ T : Module.End ℝ V, (hT : T ∈ adjoinOne S) →
      MapsTo (dualOrbitOp hpos hv hT) K K)
    {ξ : WeakAlgDual (semigroupOrbitIdeal S v)} (hξK : ξ ∈ K)
    (hξv : ξ ⟨v, mem_semigroupOrbitIdeal_self S v⟩ = 1)
    {M : ℝ} (hM : ∀ T : Module.End ℝ V, (hT : T ∈ adjoinOne S) →
      ξ (restrictSemigroupOrbitIdeal hpos hv hT ⟨v, mem_semigroupOrbitIdeal_self S v⟩) ≤ M) :
    HasDagger hpos hv K := by
  let v₀ : semigroupOrbitIdeal S v := ⟨v, mem_semigroupOrbitIdeal_self S v⟩
  let vals : Set ℝ :=
    {r : ℝ | ∃ (T : Module.End ℝ V) (hT : T ∈ adjoinOne S),
      ξ (restrictSemigroupOrbitIdeal hpos hv hT v₀) = r}
  have h1_mem : (1 : ℝ) ∈ vals := by
    refine ⟨1, (adjoinOne S).one_mem, ?_⟩
    have hv1 : restrictSemigroupOrbitIdeal hpos hv (adjoinOne S).one_mem v₀ = v₀ := by
      ext; rfl
    rw [hv1, hξv]
  have hbdd : BddAbove vals := by
    refine ⟨M, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact hM T hT
  have hs_ge_one : 1 ≤ sSup vals := le_csSup hbdd h1_mem
  have hs_pos : 0 < sSup vals := zero_lt_one.trans_le hs_ge_one
  obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup ⟨1, h1_mem⟩ (half_lt_self hs_pos)
  obtain ⟨T₀, hT₀, hr_eq⟩ := hr_mem
  have hr_pos : 0 < r := (half_pos hs_pos).trans hr_gt
  refine ⟨r⁻¹ • dualOrbitOp hpos hv hT₀ ξ,
    K.smul_mem (inv_nonneg.mpr hr_pos.le) (hinv T₀ hT₀ hξK), ?_, ?_⟩
  · rw [WeakAlgDual.smul_apply, dualOrbitOp_apply, hr_eq, inv_mul_cancel₀ hr_pos.ne']
  · intro T hT
    rw [WeakAlgDual.smul_apply, dualOrbitOp_apply]
    have hcomp : restrictSemigroupOrbitIdeal hpos hv hT₀
        (restrictSemigroupOrbitIdeal hpos hv hT v₀) =
        restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).mul_mem hT₀ hT) v₀ := by
      ext; rfl
    rw [hcomp]
    have hle_sup : ξ (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).mul_mem hT₀ hT) v₀) ≤
        sSup vals :=
      le_csSup hbdd ⟨T₀ * T, (adjoinOne S).mul_mem hT₀ hT, rfl⟩
    have hsup_le_2r : sSup vals ≤ 2 * r := by linarith
    calc
      r⁻¹ * ξ (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).mul_mem hT₀ hT) v₀)
        ≤ r⁻¹ * sSup vals := mul_le_mul_of_nonneg_left hle_sup (inv_nonneg.mpr hr_pos.le)
      _ ≤ r⁻¹ * (2 * r) := mul_le_mul_of_nonneg_left hsup_le_2r (inv_nonneg.mpr hr_pos.le)
      _ = 2 := by field_simp

/-- Predicate for a weak-* closed, `S*`-invariant subcone
`K ≤ WeakAlgDual.positiveCone (semigroupOrbitIdeal S v)` satisfying `HasDagger hpos hv K`. -/
def IsInvClosedCone {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    (K : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))) : Prop :=
  K ≤ WeakAlgDual.positiveCone (semigroupOrbitIdeal S v) ∧
  IsClosed (K : Set (WeakAlgDual (semigroupOrbitIdeal S v))) ∧
  (∀ T : Module.End ℝ V, (hT : T ∈ adjoinOne S) → MapsTo (dualOrbitOp hpos hv hT) K K) ∧
  HasDagger hpos hv K

/-- Existence of a minimal weak-* closed `S*`-invariant subcone `C₁` satisfying
`HasDagger hpos hv C₁`, via Zorn's lemma and compactness of normalized bounded slices. -/
theorem exists_minimal_invClosedCone {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    (hC_dagger : HasDagger hpos hv (WeakAlgDual.positiveCone (semigroupOrbitIdeal S v))) :
    ∃ C₁ : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v)),
      IsInvClosedCone hpos hv C₁ ∧
      ∀ K : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v)),
        IsInvClosedCone hpos hv K → K ≤ C₁ → K = C₁ := by
  let W := semigroupOrbitIdeal S v
  let v₀ : W := ⟨v, mem_semigroupOrbitIdeal_self S v⟩
  let C := WeakAlgDual.positiveCone W
  let P : Type _ := {K : PointedCone ℝ (WeakAlgDual W) // IsInvClosedCone hpos hv K}
  let C_elem : P :=
    ⟨C, le_rfl, WeakAlgDual.isClosed_positiveCone,
      fun _ hT _ hξ ↦ dualOrbitOp_mem_positiveCone hpos hv hT hξ, hC_dagger⟩
  let slice (K : PointedCone ℝ (WeakAlgDual W)) : Set (WeakAlgDual W) :=
    {ξ : WeakAlgDual W | ξ ∈ K ∧ ξ v₀ = 1 ∧
      ∀ T : Module.End ℝ V, (hT : T ∈ adjoinOne S) →
        ξ (restrictSemigroupOrbitIdeal hpos hv hT v₀) ≤ 2}
  have hslice_closed : ∀ K : PointedCone ℝ (WeakAlgDual W),
      IsClosed (K : Set (WeakAlgDual W)) → IsClosed (slice K) := by
    intro K hKcl
    have heq : slice K = (K : Set (WeakAlgDual W)) ∩
        {ξ : WeakAlgDual W | ξ v₀ = 1} ∩
        ⋂ (T : Module.End ℝ V) (hT : T ∈ adjoinOne S),
          {ξ : WeakAlgDual W | ξ (restrictSemigroupOrbitIdeal hpos hv hT v₀) ≤ 2} := by
      ext ξ
      simp only [mem_inter_iff, SetLike.mem_coe, mem_ofPred_eq, mem_iInter, and_assoc]
      rfl
    rw [heq]
    exact (hKcl.inter (isClosed_eq (WeakAlgDual.eval_continuous v₀) continuous_const)).inter
      (isClosed_iInter fun T ↦ isClosed_iInter fun hT ↦
        isClosed_le (WeakAlgDual.eval_continuous _) continuous_const)
  have hsliceC_compact : IsCompact (slice C) := by
    refine WeakAlgDual.isCompact_of_isClosed_of_forall_exists_abs_le
      (hslice_closed C WeakAlgDual.isClosed_positiveCone) fun u ↦ ?_
    have horb_nonneg : ∀ a ∈ semigroupOrbit S v, 0 ≤ a :=
      fun _ h ↦ monoidOrbit_nonneg (fun _ hT ↦ adjoinOne_monotone hpos hT) hv h
    obtain ⟨q, a, ha, h1, h2⟩ := (mem_orderIdeal_iff_exists_fin horb_nonneg).mp u.2
    have ha_mem : ∀ i : Fin q, a i ∈ W := fun i ↦ mem_orderIdeal_of_mem (ha i)
    refine ⟨2 * (q : ℝ), fun ξ hξ ↦ ?_⟩
    have hterm : ∀ i : Fin q, ξ ⟨a i, ha_mem i⟩ ≤ 2 := by
      intro i
      obtain ⟨T, hT, hTeq⟩ := ha i
      have hteq : (⟨a i, ha_mem i⟩ : W) = restrictSemigroupOrbitIdeal hpos hv hT v₀ := by
        ext
        exact hTeq.symm
      rw [hteq]
      exact hξ.2.2 T hT
    let s : W := ⟨∑ i, a i, W.sum_mem fun i _ ↦ ha_mem i⟩
    have hs_eq : s = ∑ i : Fin q, (⟨a i, ha_mem i⟩ : W) := by
      ext
      simp [s]
    calc
      |ξ u| ≤ ξ s := WeakAlgDual.abs_apply_le_of_mem_positiveCone hξ.1 h1 h2
      _ = ∑ i : Fin q, ξ ⟨a i, ha_mem i⟩ := by rw [hs_eq, map_sum]
      _ ≤ ∑ _i : Fin q, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * (q : ℝ) := by simp [mul_comm]
  have hzorn : ∀ 𝒞 : Set Pᵒᵈ, IsChain (· ≤ ·) 𝒞 → BddAbove 𝒞 := by
    intro 𝒞 hchain
    rcases 𝒞.eq_empty_or_nonempty with rfl | ⟨K₀_dual, hK₀𝒞⟩
    · exact ⟨OrderDual.toDual C_elem, fun _ h ↦ False.elim h⟩
    · let K₀ : P := OrderDual.ofDual K₀_dual
      let 𝒞' : Set (PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))) :=
        (fun x : Pᵒᵈ ↦ (OrderDual.ofDual x).1) '' 𝒞
      have hK₀𝒞' : K₀.1 ∈ 𝒞' := ⟨K₀_dual, hK₀𝒞, rfl⟩
      have h𝒞'P : ∀ K ∈ 𝒞', IsInvClosedCone hpos hv K := by
        rintro _ ⟨K, _, rfl⟩
        exact (OrderDual.ofDual K).2
      have hsInf_le_C : sInf 𝒞' ≤ C := (sInf_le hK₀𝒞').trans K₀.2.1
      have hsInf_closed :
          IsClosed ((sInf 𝒞' : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))) :
            Set (WeakAlgDual (semigroupOrbitIdeal S v))) := by
        have hcoe : ((sInf 𝒞' : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))) :
            Set (WeakAlgDual (semigroupOrbitIdeal S v))) =
            ⋂ K ∈ 𝒞', (K : Set (WeakAlgDual (semigroupOrbitIdeal S v))) := by
          ext ξ
          simp
        rw [hcoe]
        exact isClosed_iInter fun (K : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))) ↦
          isClosed_iInter fun (hK : K ∈ 𝒞') ↦ (h𝒞'P K hK).2.1
      have hsInf_inv : ∀ T : Module.End ℝ V, (hT : T ∈ adjoinOne S) →
          MapsTo (dualOrbitOp hpos hv hT)
            ((sInf 𝒞' : PointedCone ℝ (WeakAlgDual W)) : Set (WeakAlgDual W))
            ((sInf 𝒞' : PointedCone ℝ (WeakAlgDual W)) : Set (WeakAlgDual W)) := by
        intro T hT ξ hξ
        simp only [SetLike.mem_coe, Submodule.mem_sInf] at hξ ⊢
        intro K hK
        exact (h𝒞'P K hK).2.2.1 T hT (hξ K hK)
      have hne_iInter : (⋂ K : 𝒞, slice (OrderDual.ofDual K.1).1).Nonempty := by
        have : Nonempty 𝒞 := ⟨⟨K₀_dual, hK₀𝒞⟩⟩
        have hcomp : ∀ K : 𝒞, IsCompact (slice (OrderDual.ofDual K.1).1) := fun K ↦
          hsliceC_compact.of_isClosed_subset
            (hslice_closed (OrderDual.ofDual K.1).1 (OrderDual.ofDual K.1).2.2.1)
            fun ξ hξ ↦ ⟨(OrderDual.ofDual K.1).2.1 hξ.1, hξ.2⟩
        have hne : ∀ K : 𝒞, (slice (OrderDual.ofDual K.1).1).Nonempty := by
          intro K
          have hd : HasDagger hpos hv (OrderDual.ofDual K.1).1 := (OrderDual.ofDual K.1).2.2.2.2
          rcases hd with ⟨ξ, hξK, hξ1, hξ2⟩
          exact ⟨ξ, hξK, hξ1, hξ2⟩
        have hcl : ∀ K : 𝒞, IsClosed (slice (OrderDual.ofDual K.1).1) :=
          fun K ↦ hslice_closed (OrderDual.ofDual K.1).1 (OrderDual.ofDual K.1).2.2.1
        have hdir : Directed (· ⊇ ·) (fun K : 𝒞 ↦ slice (OrderDual.ofDual K.1).1) := by
          intro K₁ K₂
          rcases hchain.total K₁.2 K₂.2 with hle | hle
          · exact ⟨K₂, fun _ h ↦ ⟨hle h.1, h.2⟩, fun _ h ↦ h⟩
          · exact ⟨K₁, fun _ h ↦ h, fun _ h ↦ ⟨hle h.1, h.2⟩⟩
        exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          (fun K : 𝒞 ↦ slice (OrderDual.ofDual K.1).1) hdir hne hcomp hcl
      obtain ⟨ξ, hξ⟩ := hne_iInter
      have hξ₀ := mem_iInter.mp hξ ⟨K₀_dual, hK₀𝒞⟩
      have hξ_sInf : ξ ∈ sInf 𝒞' := by
        rw [Submodule.mem_sInf]
        rintro _ ⟨K, hK, rfl⟩
        exact (mem_iInter.mp hξ ⟨K, hK⟩).1
      have hdag_inf : HasDagger hpos hv (sInf 𝒞') := ⟨ξ, hξ_sInf, hξ₀.2.1, hξ₀.2.2⟩
      have hK_infP : IsInvClosedCone hpos hv (sInf 𝒞') :=
        ⟨hsInf_le_C, hsInf_closed, hsInf_inv, hdag_inf⟩
      let K_inf : {K : PointedCone ℝ (WeakAlgDual W) // IsInvClosedCone hpos hv K} :=
        ⟨sInf 𝒞', hK_infP⟩
      exact ⟨(OrderDual.toDual K_inf : Pᵒᵈ), fun K hK ↦ sInf_le (s := 𝒞') ⟨K, hK, rfl⟩⟩
  obtain ⟨C₁_dual, hC₁max⟩ := zorn_le (α := Pᵒᵈ) hzorn
  let C₁ : P := OrderDual.ofDual C₁_dual
  refine ⟨C₁.1, C₁.2, fun K hKP hle ↦ ?_⟩
  have hge : C₁.1 ≤ K := hC₁max (b := OrderDual.toDual ⟨K, hKP⟩) hle
  exact le_antisymm hle hge

private noncomputable def coneImageIdAdd {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    (C₁ : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v)))
    {T : Module.End ℝ V} (hT : T ∈ adjoinOne S) :
    PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v)) :=
  C₁.map (LinearMap.id + (dualOrbitOp hpos hv hT).toLinearMap)

private lemma coneImageIdAdd_eq_C₁ {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    {v : V} (hv : 0 ≤ v)
    {C₁ : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))}
    (hC₁ : IsInvClosedCone hpos hv C₁)
    (hC₁_min : ∀ K : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v)),
      IsInvClosedCone hpos hv K → K ≤ C₁ → K = C₁)
    {T : Module.End ℝ V} (hT : T ∈ adjoinOne S) :
    coneImageIdAdd hpos hv C₁ hT = C₁ := by
  let W := semigroupOrbitIdeal S v
  let v₀ : W := ⟨v, mem_semigroupOrbitIdeal_self S v⟩
  let C_T := coneImageIdAdd hpos hv C₁ hT
  have hle : C_T ≤ C₁ := by
    rintro _ ⟨η, hη, rfl⟩
    exact C₁.add_mem hη (hC₁.2.2.1 T hT hη)
  have hinv : ∀ T' : Module.End ℝ V, (hT' : T' ∈ adjoinOne S) →
      MapsTo (dualOrbitOp hpos hv hT') C_T C_T := by
    rintro T' hT' _ ⟨η, hη, rfl⟩
    refine ⟨dualOrbitOp hpos hv hT' η, hC₁.2.2.1 T' hT' hη, ?_⟩
    change dualOrbitOp hpos hv hT' η + dualOrbitOp hpos hv hT (dualOrbitOp hpos hv hT' η) =
      dualOrbitOp hpos hv hT' (η + dualOrbitOp hpos hv hT η)
    rw [map_add, dualOrbitOp_comm hpos hcomm hv hT' hT η]
  have hdag : HasDagger hpos hv C_T := by
    obtain ⟨ξ, hξC₁, hξv, hξ2⟩ := hC₁.2.2.2
    let ζ : WeakAlgDual W := ξ + dualOrbitOp hpos hv hT ξ
    have hζC_T : ζ ∈ C_T := ⟨ξ, hξC₁, rfl⟩
    have hT_nonneg : 0 ≤ ξ (restrictSemigroupOrbitIdeal hpos hv hT v₀) := by
      refine hC₁.1 hξC₁ _ ?_
      change (0 : V) ≤ T v
      simpa only [map_zero] using adjoinOne_monotone hpos hT hv
    have hζv_pos : 0 < ζ v₀ := by
      change 0 < ξ v₀ + ξ (restrictSemigroupOrbitIdeal hpos hv hT v₀)
      linarith
    have hζv_nonneg : 0 ≤ ζ v₀ := hζv_pos.le
    have hζ_res : ((ζ v₀)⁻¹ • ζ) ∈ C_T :=
      C_T.smul_mem (inv_nonneg.mpr hζv_nonneg) hζC_T
    refine hasDagger_of_bddAbove hpos hv hinv hζ_res ?_ (M := (ζ v₀)⁻¹ * 4) ?_
    · rw [WeakAlgDual.smul_apply, inv_mul_cancel₀ hζv_pos.ne']
    · intro T' hT'
      rw [WeakAlgDual.smul_apply]
      have h1 : ξ (restrictSemigroupOrbitIdeal hpos hv hT' v₀) ≤ 2 := hξ2 T' hT'
      have h2 : dualOrbitOp hpos hv hT ξ (restrictSemigroupOrbitIdeal hpos hv hT' v₀) ≤ 2 := by
        rw [dualOrbitOp_apply]
        have hcomp : restrictSemigroupOrbitIdeal hpos hv hT
            (restrictSemigroupOrbitIdeal hpos hv hT' v₀) =
            restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).mul_mem hT hT') v₀ := by
          ext; rfl
        rw [hcomp]
        exact hξ2 (T * T') ((adjoinOne S).mul_mem hT hT')
      have hsum_le : ζ (restrictSemigroupOrbitIdeal hpos hv hT' v₀) ≤ 4 := by
        change ξ (restrictSemigroupOrbitIdeal hpos hv hT' v₀) +
          dualOrbitOp hpos hv hT ξ (restrictSemigroupOrbitIdeal hpos hv hT' v₀) ≤ 4
        linarith
      exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hζv_nonneg)
  have hcl : IsClosed (C_T : Set (WeakAlgDual W)) := by
    rw [isClosed_iff_ultrafilter]
    intro μ U hUμ hUC_T
    have hex : ∀ x : WeakAlgDual W,
        ∃ η : WeakAlgDual W, x ∈ C_T → η ∈ C₁ ∧ η + dualOrbitOp hpos hv hT η = x := by
      intro x
      by_cases hx : x ∈ C_T
      · obtain ⟨η, hη, rfl⟩ := hx
        exact ⟨η, fun _ ↦ ⟨hη, rfl⟩⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose η hη using hex
    have horb_nonneg : ∀ a ∈ semigroupOrbit S v, 0 ≤ a :=
      fun _ h ↦ monoidOrbit_nonneg (fun _ hT' ↦ adjoinOne_monotone hpos hT') hv h
    have hbdd : ∀ u : W, ∃ r : ℝ, {x : WeakAlgDual W | |η x u| ≤ r} ∈ U := by
      intro u
      obtain ⟨q, a, ha, h1, h2⟩ := (mem_orderIdeal_iff_exists_fin horb_nonneg).mp u.2
      let s : W := ⟨∑ i, a i, W.sum_mem fun i _ ↦ mem_orderIdeal_of_mem (ha i)⟩
      have hs_nonneg : 0 ≤ s :=
        show (0 : V) ≤ ∑ i, a i from Finset.sum_nonneg fun i _ ↦ horb_nonneg (a i) (ha i)
      refine ⟨|μ s| + 1, ?_⟩
      have hev_s : {x : WeakAlgDual W | |x s - μ s| ≤ 1} ∈ U :=
        (WeakAlgDual.tendsto_iff.mp hUμ s) (Metric.closedBall_mem_nhds (μ s) zero_lt_one)
      refine Filter.mem_of_superset (Filter.inter_mem hUC_T hev_s) fun x ⟨hxC_T, hxs⟩ ↦ ?_
      obtain ⟨hηC₁, hηeq⟩ := hη x hxC_T
      have hη_pos : η x ∈ WeakAlgDual.positiveCone W := hC₁.1 hηC₁
      have hTs_nonneg : 0 ≤ restrictSemigroupOrbitIdeal hpos hv hT s := by
        have h0 : T (0 : V) ≤ T (s : V) := adjoinOne_monotone hpos hT hs_nonneg
        rw [map_zero] at h0
        exact h0
      have hdual_nonneg : 0 ≤ dualOrbitOp hpos hv hT (η x) s := hη_pos _ hTs_nonneg
      have hle_xs : η x s ≤ x s := by
        have hxeq : x s = η x s + dualOrbitOp hpos hv hT (η x) s := by
          conv_lhs => rw [← hηeq, WeakAlgDual.add_apply]
        linarith
      have habs_xs : x s ≤ |μ s| + 1 := by
        have := (abs_sub_le_iff.mp (mem_ofPred_eq.mp hxs)).1
        linarith [le_abs_self (μ s)]
      calc
        |η x u| ≤ η x s := WeakAlgDual.abs_apply_le_of_mem_positiveCone hη_pos h1 h2
        _ ≤ x s := hle_xs
        _ ≤ |μ s| + 1 := habs_xs
    obtain ⟨η₀, hUη₀⟩ := WeakAlgDual.exists_tendsto_ultrafilter_of_forall_exists_abs_le U η hbdd
    have hη₀C₁ : η₀ ∈ C₁ :=
      hC₁.2.1.mem_of_tendsto hUη₀
        (Filter.mem_of_superset hUC_T fun x hx ↦ (hη x hx).1)
    have hcont : Continuous (fun y : WeakAlgDual W ↦ y + dualOrbitOp hpos hv hT y) :=
      continuous_id.add (dualOrbitOp hpos hv hT).continuous
    have hlim₁ : Tendsto (fun x ↦ η x + dualOrbitOp hpos hv hT (η x)) U
        (𝓝 (η₀ + dualOrbitOp hpos hv hT η₀)) :=
      hcont.continuousAt.tendsto.comp hUη₀
    have hlim₂ : Tendsto (fun x ↦ η x + dualOrbitOp hpos hv hT (η x)) U (𝓝 μ) :=
      Tendsto.congr' (Filter.mem_of_superset hUC_T fun x hx ↦ by
        simpa only [mem_ofPred_eq] using (hη x hx).2.symm) hUμ
    have hμ_eq : μ = η₀ + dualOrbitOp hpos hv hT η₀ := tendsto_nhds_unique hlim₂ hlim₁
    rw [hμ_eq]
    exact ⟨η₀, hη₀C₁, rfl⟩
  exact hC₁_min C_T ⟨hle.trans hC₁.1, hcl, hinv, hdag⟩ hle

/-- Every extremal ray generator `J` of a minimal cone `C₁` satisfying `IsInvClosedCone` has
`J v ≠ 0` and is a joint eigenfunctional of `adjoinOne S` on `semigroupOrbitIdeal S v`. -/
theorem extremeRay_eigenfunctional {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    {v : V} (hv : 0 ≤ v)
    {C₁ : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v))}
    (hC₁ : IsInvClosedCone hpos hv C₁)
    (hC₁_min : ∀ K : PointedCone ℝ (WeakAlgDual (semigroupOrbitIdeal S v)),
      IsInvClosedCone hpos hv K → K ≤ C₁ → K = C₁)
    {J : WeakAlgDual (semigroupOrbitIdeal S v)}
    (hJ : PointedCone.IsExtremeRay C₁ J) :
    J ⟨v, mem_semigroupOrbitIdeal_self S v⟩ ≠ 0 ∧
      ∀ (T : Module.End ℝ V) (hT : T ∈ adjoinOne S) (u : semigroupOrbitIdeal S v),
        J (restrictSemigroupOrbitIdeal hpos hv hT u) =
          (J ⟨v, mem_semigroupOrbitIdeal_self S v⟩)⁻¹ *
            J (restrictSemigroupOrbitIdeal hpos hv hT ⟨v, mem_semigroupOrbitIdeal_self S v⟩) *
            J u := by
  let W := semigroupOrbitIdeal S v
  let v₀ : W := ⟨v, mem_semigroupOrbitIdeal_self S v⟩
  have h_eig : ∀ (T : Module.End ℝ V) (hT : T ∈ adjoinOne S),
      ∃ c : ℝ, 0 ≤ c ∧ dualOrbitOp hpos hv hT J = c • J := by
    intro T hT
    have hJ_mem : J ∈ coneImageIdAdd hpos hv C₁ hT := by
      rw [coneImageIdAdd_eq_C₁ hpos hcomm hv hC₁ hC₁_min hT]
      exact hJ.mem
    obtain ⟨η, hηC₁, hηeq⟩ := hJ_mem
    obtain ⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩⟩ :=
      hJ.eq_smul_of_add_eq hηC₁ (hC₁.2.2.1 T hT hηC₁) hηeq
    have ha_ne : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha_eq
      subst ha_eq
      rw [map_zero] at hηeq
      exact hJ.ne_zero hηeq.symm
    refine ⟨a⁻¹ * b, mul_nonneg (inv_nonneg.mpr ha) hb, ?_⟩
    calc
      dualOrbitOp hpos hv hT J = dualOrbitOp hpos hv hT (a⁻¹ • η) := by
        rw [ha_eq, inv_smul_smul₀ ha_ne]
      _ = a⁻¹ • dualOrbitOp hpos hv hT η := map_smul _ _ _
      _ = a⁻¹ • (b • J) := by rw [hb_eq]
      _ = (a⁻¹ * b) • J := smul_smul _ _ _
  choose c hc_nonneg hc_eq using h_eig
  have hJv₀ : J v₀ ≠ 0 := by
    intro hv₀
    have horb_nonneg : ∀ a ∈ semigroupOrbit S v, 0 ≤ a :=
      fun _ h ↦ monoidOrbit_nonneg (fun _ hT ↦ adjoinOne_monotone hpos hT) hv h
    have hJ0 : J = 0 := by
      ext u
      obtain ⟨q, a, ha, h1, h2⟩ := (mem_orderIdeal_iff_exists_fin horb_nonneg).mp u.2
      have ha_mem : ∀ i : Fin q, a i ∈ W := fun i ↦ mem_orderIdeal_of_mem (ha i)
      have hterm : ∀ i : Fin q, J ⟨a i, ha_mem i⟩ = 0 := by
        intro i
        obtain ⟨T, hT, hTeq⟩ := ha i
        have hteq : (⟨a i, ha_mem i⟩ : W) = restrictSemigroupOrbitIdeal hpos hv hT v₀ := by
          ext; exact hTeq.symm
        rw [hteq, ← dualOrbitOp_apply, hc_eq T hT, WeakAlgDual.smul_apply, hv₀, mul_zero]
      let s : W := ⟨∑ i, a i, W.sum_mem fun i _ ↦ ha_mem i⟩
      have hs_eq : s = ∑ i : Fin q, (⟨a i, ha_mem i⟩ : W) := by
        ext; simp [s]
      have habs : |J u| ≤ J s :=
        WeakAlgDual.abs_apply_le_of_mem_positiveCone (hC₁.1 hJ.mem) h1 h2
      rw [hs_eq, map_sum] at habs
      simp only [hterm, Finset.sum_const_zero] at habs
      exact abs_nonpos_iff.mp habs
    exact hJ.ne_zero hJ0
  refine ⟨hJv₀, fun T hT u ↦ ?_⟩
  have hcv : J (restrictSemigroupOrbitIdeal hpos hv hT v₀) = c T hT * J v₀ := by
    rw [← dualOrbitOp_apply, hc_eq T hT, WeakAlgDual.smul_apply]
  have hcu : J (restrictSemigroupOrbitIdeal hpos hv hT u) = c T hT * J u := by
    rw [← dualOrbitOp_apply, hc_eq T hT, WeakAlgDual.smul_apply]
  change J (restrictSemigroupOrbitIdeal hpos hv hT u) =
    (J v₀)⁻¹ * J (restrictSemigroupOrbitIdeal hpos hv hT v₀) * J u
  rw [hcv, hcu]
  field_simp

end ConeMinimality

end Papers.arxiv_2512_10646
