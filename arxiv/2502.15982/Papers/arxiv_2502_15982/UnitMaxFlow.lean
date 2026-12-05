module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Mathlib.Data.Set.Card

import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Unit-Capacity Max-Flow / Min-Cut (`arXiv:2502.15982`, Section 5)

Deterministic polynomial-time Edmonds–Karp / Dinic augmenting-path algorithm on `0/1` capacity
networks over `Fin N`, providing:
- `IsUnitFlow`, `unitFlowValue`, `unitSTCutCap`, and `unitFlowValue_le_unitSTCutCap` (weak
  duality);
- `exists_polyTime_unitMaxFlow_minCut`: exact polynomial-time computation of a maximum unit `s-t`
  flow and minimum `s-t` cut capacity.
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section UnitMaxFlowMinCut

/-- Feasibility predicate for a unit-capacity `s-t` flow on `Fin N` with `0/1` edge capacities
`cap : Fin N → Fin N → Bool`: capacity constraint and flow conservation at all internal
vertices `v ≠ s, t`. -/
def IsUnitFlow {N : ℕ} (cap flow : Fin N → Fin N → Bool) (s t : Fin N) : Prop :=
  (∀ u v : Fin N, flow u v = true → cap u v = true) ∧
    ∀ v : Fin N, v ≠ s → v ≠ t →
      ({w : Fin N | flow v w = true}).ncard = ({u : Fin N | flow u v = true}).ncard

lemma isUnitFlow_def {N : ℕ} (cap flow : Fin N → Fin N → Bool) (s t : Fin N) :
    IsUnitFlow cap flow s t =
      ((∀ u v : Fin N, flow u v = true → cap u v = true) ∧
        ∀ v : Fin N, v ≠ s → v ≠ t →
          ({w : Fin N | flow v w = true}).ncard = ({u : Fin N | flow u v = true}).ncard) := by rfl

@[simp, grind =]
lemma isUnitFlow_iff {N : ℕ} {cap flow : Fin N → Fin N → Bool} {s t : Fin N} :
    IsUnitFlow cap flow s t ↔
      (∀ u v : Fin N, flow u v = true → cap u v = true) ∧
        ∀ v : Fin N, v ≠ s → v ≠ t →
          ({w : Fin N | flow v w = true}).ncard = ({u : Fin N | flow u v = true}).ncard := Iff.rfl

/-- Net flow value leaving source `s` for a `0/1` flow matrix `flow`. -/
noncomputable def unitFlowValue {N : ℕ} (flow : Fin N → Fin N → Bool) (s : Fin N) : ℤ :=
  (({w : Fin N | flow s w = true}).ncard : ℤ) - (({u : Fin N | flow u s = true}).ncard : ℤ)

lemma unitFlowValue_def {N : ℕ} (flow : Fin N → Fin N → Bool) (s : Fin N) :
    unitFlowValue flow s =
      (({w : Fin N | flow s w = true}).ncard : ℤ) -
        (({u : Fin N | flow u s = true}).ncard : ℤ) := by rfl

/-- Capacity of an `s-t` vertex cut `S ⊆ Fin N` in a unit-capacity network. -/
noncomputable def unitSTCutCap {N : ℕ} (cap : Fin N → Fin N → Bool) (S : Set (Fin N)) : ℕ :=
  ({p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∉ S ∧ cap p.1 p.2 = true}).ncard

lemma unitSTCutCap_def {N : ℕ} (cap : Fin N → Fin N → Bool) (S : Set (Fin N)) :
    unitSTCutCap cap S =
      ({p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∉ S ∧ cap p.1 p.2 = true}).ncard := by rfl


private lemma flow_cut_sum_eq {N : ℕ} (flow : Fin N → Fin N → Bool) {s t : Fin N}
    (hst : s ≠ t) (hcons : ∀ v : Fin N, v ≠ s → v ≠ t →
      ({w : Fin N | flow v w = true}).ncard = ({u : Fin N | flow u v = true}).ncard)
    (pS : Fin N → Bool) (hs : pS s = true) (ht : pS t = false) :
    unitFlowValue flow s =
      (∑ u : Fin N, ∑ v : Fin N,
        if pS u && !pS v && flow u v then (1 : ℤ) else 0) -
      (∑ u : Fin N, ∑ v : Fin N,
        if pS u && !pS v && flow v u then (1 : ℤ) else 0) := by
  let outF : Fin N → ℤ := fun u ↦ ∑ v : Fin N, if flow u v then 1 else 0
  let inF : Fin N → ℤ := fun u ↦ ∑ v : Fin N, if flow v u then 1 else 0
  have hval : unitFlowValue flow s = outF s - inF s := by
    simp only [unitFlowValue, outF, inF, ncard_setOf_eq_sum]
    push_cast; rfl
  have hsumS : ∑ u : Fin N, (if pS u then outF u - inF u else 0) = outF s - inF s := by
    rw [Finset.sum_eq_single s]
    · simp [hs]
    · intro v _ hvs
      by_cases hvS : pS v = true
      · have hvt : v ≠ t := fun h ↦ by subst h; exact Bool.noConfusion (ht.symm.trans hvS)
        have hcv := hcons v hvs hvt
        simp only [ncard_setOf_eq_sum] at hcv
        have : outF v = inF v := by
          simp only [outF, inF]; exact_mod_cast hcv
        simp [hvS, this]
      · simp [Bool.eq_false_iff.mpr hvS]
    · intro h; exact (h (Finset.mem_univ s)).elim
  rw [hval, ← hsumS]
  have hout : ∑ u : Fin N, (if pS u then outF u else 0) =
      ∑ u : Fin N, ∑ v : Fin N, if pS u && flow u v then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    cases pS u <;> simp [outF]
  have hin : ∑ u : Fin N, (if pS u then inF u else 0) =
      ∑ u : Fin N, ∑ v : Fin N, if pS u && flow v u then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    cases pS u <;> simp [inF]
  have hsub : ∑ u : Fin N, (if pS u then outF u - inF u else 0) =
      (∑ u : Fin N, (if pS u then outF u else 0)) -
        (∑ u : Fin N, (if pS u then inF u else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    cases pS u <;> simp
  rw [hsub, hout, hin]
  have hsplit1 : ∑ u : Fin N, ∑ v : Fin N, (if pS u && flow u v then (1 : ℤ) else 0) =
      (∑ u : Fin N, ∑ v : Fin N, if pS u && pS v && flow u v then (1 : ℤ) else 0) +
      (∑ u : Fin N, ∑ v : Fin N, if pS u && !pS v && flow u v then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by
        cases pS u <;> cases pS v <;> cases flow u v <;> simp
  have hsplit2 : ∑ u : Fin N, ∑ v : Fin N, (if pS u && flow v u then (1 : ℤ) else 0) =
      (∑ u : Fin N, ∑ v : Fin N, if pS u && pS v && flow v u then (1 : ℤ) else 0) +
      (∑ u : Fin N, ∑ v : Fin N, if pS u && !pS v && flow v u then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by
        cases pS u <;> cases pS v <;> cases flow v u <;> simp
  have hswap : (∑ u : Fin N, ∑ v : Fin N, if pS u && pS v && flow u v then (1 : ℤ) else 0) =
      (∑ u : Fin N, ∑ v : Fin N, if pS u && pS v && flow v u then (1 : ℤ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
      cases pS u <;> cases pS v <;> simp
  rw [hsplit1, hsplit2, hswap]; omega

/-- Weak duality for unit-capacity `s-t` flows: every feasible `s-t` flow has value at most the
capacity of every `s-t` cut. -/
theorem unitFlowValue_le_unitSTCutCap {N : ℕ} {cap flow : Fin N → Fin N → Bool} {s t : Fin N}
    (hst : s ≠ t) (hflow : IsUnitFlow cap flow s t) {S : Set (Fin N)} (hs : s ∈ S) (ht : t ∉ S) :
    unitFlowValue flow s ≤ (unitSTCutCap cap S : ℤ) := by
  classical
  let pS : Fin N → Bool := fun u ↦ decide (u ∈ S)
  have hps : pS s = true := decide_eq_true hs
  have hpt : pS t = false := decide_eq_false ht
  rw [flow_cut_sum_eq flow hst hflow.2 pS hps hpt]
  have hcut : (unitSTCutCap cap S : ℤ) =
      ∑ u : Fin N, ∑ v : Fin N, if pS u && !pS v && cap u v then (1 : ℤ) else 0 := by
    have hp : ({p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∉ S ∧ cap p.1 p.2 = true} : Set _) =
        {p : Fin N × Fin N | (pS p.1 && !pS p.2 && cap p.1 p.2) = true} := by
      ext ⟨u, v⟩; simp [pS, and_assoc]
    rw [unitSTCutCap_def, hp, ncard_setOf_eq_sum]
    push_cast
    rw [Fintype.sum_prod_type]
  have hle1 : (∑ u : Fin N, ∑ v : Fin N,
      if pS u && !pS v && flow u v then (1 : ℤ) else 0) ≤
      (∑ u : Fin N, ∑ v : Fin N, if pS u && !pS v && cap u v then (1 : ℤ) else 0) := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    cases hpu : pS u <;> cases hpv : pS v <;> cases hf : flow u v <;> simp
    · split_ifs <;> omega
    · simp [hflow.1 u v hf]
  have hnn2 : 0 ≤ ∑ u : Fin N, ∑ v : Fin N,
      if pS u && !pS v && flow v u then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
  omega

private def resEdge (N : ℕ) (cap flow : List Bool) (u v : ℕ) : Bool :=
  (cap.getD (u * N + v) false && !flow.getD (u * N + v) false) || flow.getD (v * N + u) false

private lemma polyTime_resEdge {α αΓ : Type} {ea : α → List αΓ}
    {N u v : α → ℕ} {cap flow : α → List Bool}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hcap : ComputableInPolyTime ea id cap) (hflow : ComputableInPolyTime ea id flow)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBool (fun x ↦ resEdge (N x) (cap x) (flow x) (u x) (v x)) :=
  have huv := padd (pmul hu hN) hv
  have hvu := padd (pmul hv hN) hu
  ((pgetD hcap huv).and (pgetD hflow huv).not).or (pgetD hflow hvu)

private def bfsInit (N : ℕ) : List Bool := (List.range N).map fun v ↦ decide (v = 0)

private def bfsStep (N : ℕ) (cap flow : List Bool) (d : ℕ) (acc : List Bool) : List Bool :=
  acc ++ (List.range N).map fun v ↦
    acc.getD (d * N + v) false ||
      (List.range N).any fun u ↦ acc.getD (d * N + u) false && resEdge N cap flow u v

private def bfsLayers (N : ℕ) (cap flow : List Bool) : List Bool :=
  iterUnary (fun q ↦ bfsStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
    (fun p ↦ bfsInit p.1.1) ((N, cap), flow) N

private lemma polyTime_bfsLayers :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : (ℕ × List Bool) × List Bool ↦ bfsLayers p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
    (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let encV := encodeProdList encS unaryUnit
  let encVU := encodeProdList encV unaryUnit
  have hN : ComputableInPolyTime enc unaryUnit (fun p : (ℕ × List Bool) × List Bool ↦ p.1.1) :=
    pfst.comp pfst
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : (ℕ × List Bool) × List Bool ↦ bfsInit p.1.1) :=
    (hN.build_bool_list (peq psnd (pconst 0))).of_eq fun _ ↦ rfl
  have hN_V : ComputableInPolyTime encV unaryUnit
      (fun u : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × ℕ ↦ u.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hN
  have hd_V : ComputableInPolyTime encV unaryUnit
      (fun u : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × ℕ ↦ u.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hacc_V : ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun u : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × ℕ ↦ u.1.2) :=
    pfst.comp psnd
  have hN_VU : ComputableInPolyTime encVU unaryUnit
      (fun r : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
        r.1.1.1.1.1.1) := pfst.comp hN_V
  have hcap_VU : ComputableInPolyTime encVU (id : List Bool → List Bool)
      (fun r : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
        r.1.1.1.1.1.2) :=
    ((((pfst.comp pfst).comp (pfst.comp pfst)).comp pfst).comp psnd)
  have hflow_VU : ComputableInPolyTime encVU (id : List Bool → List Bool)
      (fun r : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
        r.1.1.1.1.2) :=
    (((pfst.comp pfst).comp (pfst.comp pfst)).comp psnd)
  have hd_VU : ComputableInPolyTime encVU unaryUnit
      (fun r : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
        r.1.1.1.2) := pfst.comp hd_V
  have hacc_VU : ComputableInPolyTime encVU (id : List Bool → List Bool)
      (fun r : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
        r.1.1.2) := pfst.comp hacc_V
  have hres : ComputableInPolyTime encVU encodeBool
      (fun r ↦ resEdge r.1.1.1.1.1.1 r.1.1.1.1.1.2 r.1.1.1.1.2 r.2 r.1.2) :=
    (polyTime_resEdge hN_VU hcap_VU hflow_VU psnd (pfst.comp psnd)).of_eq fun _ ↦ rfl
  have hany := hN_V.exists_lt ((pgetD hacc_VU (padd (pmul hd_VU hN_VU) psnd)).and hres)
  have hrow : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool ↦
        (List.range q.1.1.1.1).map fun v ↦
          q.2.getD (q.1.2 * q.1.1.1.1 + v) false ||
            (List.range q.1.1.1.1).any fun u ↦
              q.2.getD (q.1.2 * q.1.1.1.1 + u) false &&
                resEdge q.1.1.1.1 q.1.1.1.2 q.1.1.2 u v) :=
    ((pfst.comp pfst).comp hN).build_bool_list
      ((pgetD hacc_V (padd (pmul hd_V hN_V) psnd)).or hany)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool ↦
        bfsStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) :=
    (polyTime_list_append psnd hrow).of_eq fun _ ↦ rfl
  refine (hN.iterate_unary hinit hstep ((Polynomial.X + Polynomial.C 1) * Polynomial.X)
    fun p j hj ↦ ?_).of_eq fun _ ↦ rfl
  have hlen : ∀ k, (iterUnary (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool ↦
      bfsStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (fun p ↦ bfsInit p.1.1) p k).length = (k + 1) * p.1.1 := by
    intro k; induction k with
    | zero => rw [iterUnary_zero]; simp [bfsInit]
    | succ k ihk =>
      rw [iterUnary_succ]; dsimp only [bfsStep]
      rw [List.length_append, List.length_map, List.length_range]
      dsimp only [bfsStep] at ihk; rw [ihk]; ring
  rw [hlen j]
  have hNle : p.1.1 ≤ (enc p).length := by
    simp [enc, length_encodeProdList, length_unaryUnit]; omega
  have h1 : (j + 1) * p.1.1 ≤ (p.1.1 + 1) * p.1.1 := Nat.mul_le_mul_right _ (by omega)
  have h2 : (p.1.1 + 1) * p.1.1 ≤ ((enc p).length + 1) * (enc p).length :=
    Nat.mul_le_mul (by omega) hNle
  simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using
    h1.trans h2

private def bfsReach (N : ℕ) (cap flow : List Bool) : ℕ → ℕ → Bool
  | 0, v => decide (v = 0)
  | d + 1, v => bfsReach N cap flow d v ||
      (List.range N).any fun u ↦ bfsReach N cap flow d u && resEdge N cap flow u v

private lemma bfsReach_mono {N : ℕ} {cap flow : List Bool} {d₁ d₂ v : ℕ} (hle : d₁ ≤ d₂)
    (h : bfsReach N cap flow d₁ v = true) : bfsReach N cap flow d₂ v = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simpa using h
  | succ k ih => simp [bfsReach, ih (Nat.le_add_right d₁ k)]

private lemma bfsLayers_getD (N : ℕ) (cap flow : List Bool) :
    (bfsLayers N cap flow).length = (N + 1) * N ∧
      ∀ d ≤ N, ∀ v < N, (bfsLayers N cap flow).getD (d * N + v) false =
        bfsReach N cap flow d v := by
  let step : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ bfsStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2
  have haux : ∀ k, (iterUnary step (fun p ↦ bfsInit p.1.1) ((N, cap), flow) k).length =
      (k + 1) * N ∧
      ∀ d ≤ k, ∀ v < N,
        (iterUnary step (fun p ↦ bfsInit p.1.1) ((N, cap), flow) k).getD (d * N + v) false =
          bfsReach N cap flow d v := by
    intro k; induction k with
    | zero =>
      refine ⟨by rw [iterUnary_zero]; simp [bfsInit], fun d hd v hv ↦ ?_⟩
      obtain rfl : d = 0 := by omega
      rw [iterUnary_zero]; dsimp only [bfsInit]
      rw [zero_mul, zero_add, getD_map_range N _ false hv]; simp [bfsReach]
    | succ k ih =>
      obtain ⟨hlen, hget⟩ := ih
      dsimp only [step, bfsStep] at hlen hget
      refine ⟨?_, fun d hd v hv ↦ ?_⟩
      · rw [iterUnary_succ]; dsimp only [step, bfsStep]
        rw [List.length_append, List.length_map, List.length_range, hlen]; ring
      · rw [iterUnary_succ]; dsimp only [step, bfsStep]
        by_cases hdk : d ≤ k
        · rw [getD_append_left _ _ _ (by rw [hlen]; nlinarith)]
          exact hget d hdk v hv
        · obtain rfl : d = k + 1 := by omega
          rw [getD_append_right _ _ _ (by rw [hlen]; nlinarith)]
          have hsub : (k + 1) * N + v -
              (iterUnary (fun q ↦ q.2 ++ (List.range q.1.1.1.1).map fun v ↦
                q.2.getD (q.1.2 * q.1.1.1.1 + v) false ||
                  (List.range q.1.1.1.1).any fun u ↦
                    q.2.getD (q.1.2 * q.1.1.1.1 + u) false &&
                      resEdge q.1.1.1.1 q.1.1.1.2 q.1.1.2 u v)
                (fun p ↦ bfsInit p.1.1) ((N, cap), flow) k).length = v := by
            rw [hlen]; omega
          rw [hsub, getD_map_range N _ false hv, bfsReach, hget k le_rfl v hv]
          congr 1
          refine Bool.eq_iff_iff.mpr ?_
          simp only [List.any_eq_true, List.mem_range]
          exact exists_congr fun u ↦ and_congr_right fun hu ↦ by rw [hget k le_rfl u hu]
  exact haux N

private lemma bfsReach_self_eq (N : ℕ) (cap flow : List Bool) {v : ℕ} (hv : v < N)
    (h1 : bfsReach N cap flow N v = true) :
    bfsReach N cap flow (N - 1) v = true := by
  by_cases hN0 : N = 0
  · omega
  · by_contra hfalse
    have hnot : bfsReach N cap flow (N - 1) v = false := Bool.eq_false_iff.mpr hfalse
    have hback : ∀ (k : ℕ) (x : ℕ), x < N → bfsReach N cap flow k x = true →
        (0 < k → bfsReach N cap flow (k - 1) x = false) →
        ∃ f : Fin (k + 1) → Fin N,
          ∀ i : Fin (k + 1), bfsReach N cap flow i.1 (f i).1 = true ∧
            (0 < i.1 → bfsReach N cap flow (i.1 - 1) (f i).1 = false) := by
      intro k; induction k with
      | zero =>
        intro x hx hr _
        exact ⟨fun _ ↦ ⟨x, hx⟩, fun i ↦ by
          have hi0 : i.1 = 0 := by omega
          rw [hi0]; exact ⟨hr, fun h ↦ (Nat.not_lt_zero 0 h).elim⟩⟩
      | succ k ih =>
        intro x hx hr hprev
        have hk0 := hprev (Nat.succ_pos k)
        have hprev_eq : bfsReach N cap flow k x = false := hk0
        have hr' := hr
        rw [bfsReach, hprev_eq, Bool.false_or, List.any_eq_true] at hr'
        obtain ⟨u, hu, hur⟩ := hr'
        rw [List.mem_range] at hu
        rw [Bool.and_eq_true] at hur
        have hu_prev : 0 < k → bfsReach N cap flow (k - 1) u = false := fun hkpos ↦ by
          by_contra hcon
          have htrue : bfsReach N cap flow (k - 1) u = true :=
            Bool.eq_true_of_not_eq_false hcon
          have hcon' : bfsReach N cap flow k x = true := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkpos
            rw [show k = m + 1 by omega, bfsReach]
            simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
            exact Or.inr ⟨u, hu, by simpa [show m = k - 1 by omega] using htrue, hur.2⟩
          exact Bool.noConfusion (hcon'.symm.trans hk0)
        obtain ⟨f, hf⟩ := ih u hu hur.1 hu_prev
        let f' : Fin (k + 2) → Fin N := fun i ↦
          if hi : i.1 ≤ k then f ⟨i.1, by omega⟩ else ⟨x, hx⟩
        refine ⟨f', fun i ↦ ?_⟩
        by_cases hi : i.1 ≤ k
        · simp only [f', hi, ↓reduceDIte]
          exact hf ⟨i.1, by omega⟩
        · have hik : i.1 = k + 1 := by omega
          dsimp only [f']
          rw [dite_eq_right hi]
          simp [hik, hr, hprev_eq]
    obtain ⟨f, hf⟩ := hback N v hv h1 (fun _ ↦ hnot)
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hi1 := (hf i).1
        have hj2 := (hf j).2 (by omega)
        have hmon := bfsReach_mono (by omega : i.1 ≤ j.1 - 1) hi1
        rw [hij] at hmon
        exact Bool.noConfusion (hmon.symm.trans hj2)
      · have hj1 := (hf j).1
        have hi2 := (hf i).2 (by omega)
        have hmon := bfsReach_mono (by omega : j.1 ≤ i.1 - 1) hj1
        rw [← hij] at hmon
        exact Bool.noConfusion (hmon.symm.trans hi2)
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega

private def augDist (N : ℕ) (layers : List Bool) : ℕ :=
  ((List.range (N + 1)).filter fun d ↦ !layers.getD (d * N + 1) false).length

private lemma polyTime_augDist {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N : α → ℕ} {layers : α → List Bool}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hlayers : ComputableInPolyTime ea (id : List Bool → List Bool) layers) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ augDist (N x) (layers x)) :=
  ((hN.comp computableInPolyTime_succ_unary).count_lt
    ((pgetD (pfst.comp hlayers) (padd (pmul psnd (pfst.comp hN)) (pconst 1))).not)).of_eq
    fun _ ↦ rfl

private lemma augDist_spec {N : ℕ} (hN : 2 ≤ N) {cap flow : List Bool}
    (ht : (bfsLayers N cap flow).getD (N * N + 1) false = true) :
    let d := augDist N (bfsLayers N cap flow)
    1 ≤ d ∧ d ≤ N ∧ (bfsLayers N cap flow).getD (d * N + 1) false = true ∧
      (bfsLayers N cap flow).getD ((d - 1) * N + 1) false = false := by
  obtain ⟨_, hget⟩ := bfsLayers_getD N cap flow
  have hex : ∃ d < N + 1, (bfsLayers N cap flow).getD (d * N + 1) false = true :=
    ⟨N, lt_add_one N, ht⟩
  let d₀ := Nat.find hex
  have hd₀_spec := Nat.find_spec hex
  have hd₀_min : ∀ i < d₀, (bfsLayers N cap flow).getD (i * N + 1) false = false := fun i hi ↦
    Bool.eq_false_iff.mpr fun h ↦ Nat.find_min hex hi ⟨hi.trans hd₀_spec.1, h⟩
  have hzero : (bfsLayers N cap flow).getD (0 * N + 1) false = false := by
    rw [hget 0 (Nat.zero_le _) 1 (by omega)]; simp [bfsReach]
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0
    have h0' : d₀ = 0 := by omega
    have hz : (bfsLayers N cap flow).getD (d₀ * N + 1) false = true := hd₀_spec.2
    rw [h0'] at hz
    exact Bool.noConfusion (hzero.symm.trans hz)
  have hflt : (List.range (N + 1)).filter
      (fun i ↦ !(bfsLayers N cap flow).getD (i * N + 1) false) = List.range d₀ := by
    have hpref : List.range (N + 1) = List.range d₀ ++ (List.range (N + 1)).drop d₀ := by
      conv_lhs =>
        rw [← List.take_append_drop d₀ (List.range (N + 1)), List.take_range,
          Nat.min_eq_left (by omega)]
    rw [hpref, List.filter_append]
    have hL : (List.range d₀).filter
        (fun i ↦ !(bfsLayers N cap flow).getD (i * N + 1) false) = List.range d₀ :=
      List.filter_eq_self.mpr fun i hi ↦ by
        rw [List.mem_range] at hi; rw [hd₀_min i hi]; rfl
    have hR : ((List.range (N + 1)).drop d₀).filter
        (fun i ↦ !(bfsLayers N cap flow).getD (i * N + 1) false) = [] :=
      List.filter_eq_nil_iff.mpr fun i hi ↦ by
        have hmem : i ∈ List.range (N + 1) := List.mem_of_mem_drop hi
        rw [List.mem_range] at hmem
        have hge : d₀ ≤ i := by
          obtain ⟨k, _, hgk⟩ := List.mem_iff_getElem.mp hi
          rw [List.getElem_drop, List.getElem_range] at hgk; omega
        have h1 : bfsReach N cap flow d₀ 1 = true := by
          rw [← hget d₀ (by omega) 1 (by omega)]; exact hd₀_spec.2
        have h2 := bfsReach_mono hge h1
        rw [← hget i (by omega) 1 (by omega)] at h2
        rw [h2]; simp
    rw [hL, hR, List.append_nil]
  simp only [augDist, hflt, List.length_range]
  exact ⟨hd₀_pos, by omega, hd₀_spec.2, hd₀_min (d₀ - 1) (by omega)⟩

private def resEdgeState (N : ℕ) (cap state : List Bool) (u v : ℕ) : Bool :=
  (cap.getD (u * N + v) false && !state.getD (N + u * N + v) false) ||
    state.getD (N + v * N + u) false

private lemma polyTime_resEdgeState {α αΓ : Type} {ea : α → List αΓ}
    {N u v : α → ℕ} {cap state : α → List Bool}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hcap : ComputableInPolyTime ea (id : List Bool → List Bool) cap)
    (hstate : ComputableInPolyTime ea (id : List Bool → List Bool) state)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ resEdgeState (N x) (cap x) (state x) (u x) (v x)) :=
  have huv := padd (pmul hu hN) hv
  have hvu := padd (pmul hv hN) hu
  (((pgetD hcap huv).and (pgetD hstate (padd hN huv)).not).or
    (pgetD hstate (padd hN hvu))).of_eq fun _ ↦ by
    simp only [resEdgeState, Nat.add_assoc]

private def backtrackStep (N : ℕ) (cap layers : List Bool) (d j : ℕ) (state : List Bool) :
    List Bool :=
  let cur := ((List.range N).filter fun i ↦ state.getD i false).length
  let k := d - j - 1
  let u := ((List.range N).filter fun i ↦ !((List.range (i + 1)).any fun w ↦
    layers.getD (k * N + w) false && resEdgeState N cap state w cur)).length
  let rev := state.getD (N + cur * N + u) false
  (List.range (N + N * N)).map fun idx ↦
    if decide (idx < N) then decide (idx < u)
    else if rev then (if decide (idx = N + cur * N + u) then false else state.getD idx false)
    else (if decide (idx = N + u * N + cur) then true else state.getD idx false)

private lemma polyTime_backtrackStep :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
          (id : List Bool → List Bool)) unaryUnit)
        (encodeProdList unaryUnit (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦
        backtrackStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  let encBase := encodeProdList
    (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool)) unaryUnit
  let enc := encodeProdList encBase (encodeProdList unaryUnit (id : List Bool → List Bool))
  have hN : ComputableInPolyTime enc unaryUnit
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦ q.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp pfst))
  have hcap : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦ q.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hlayers : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hd : ComputableInPolyTime enc unaryUnit
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦ q.1.2) :=
    pfst.comp psnd
  have hj : ComputableInPolyTime enc unaryUnit
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦ q.2.1) :=
    psnd.comp pfst
  have hstate : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦ q.2.2) :=
    psnd.comp psnd
  have hcur : ComputableInPolyTime enc unaryUnit
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦
        ((List.range q.1.1.1.1).filter fun i ↦ q.2.2.getD i false).length) :=
    hN.count_lt (pgetD (pfst.comp hstate) psnd)
  have hk : ComputableInPolyTime enc unaryUnit
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦ q.1.2 - q.2.1 - 1) :=
    psub (psub hd hj) (pconst 1)
  have hu : ComputableInPolyTime enc unaryUnit
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦
        ((List.range q.1.1.1.1).filter fun i ↦ !((List.range (i + 1)).any fun w ↦
          q.1.1.2.getD ((q.1.2 - q.2.1 - 1) * q.1.1.1.1 + w) false &&
            resEdgeState q.1.1.1.1 q.1.1.1.2 q.2.2 w
              (((List.range q.1.1.1.1).filter fun t ↦ q.2.2.getD t false).length))).length) :=
    polyTime_minLt hN
      ((pgetD (pfst.comp hlayers) (padd (pmul (pfst.comp hk) (pfst.comp hN)) psnd)).and
        (polyTime_resEdgeState (pfst.comp hN) (pfst.comp hcap) (pfst.comp hstate) psnd
          (pfst.comp hcur)))
  have hrev : ComputableInPolyTime enc encodeBool
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × (ℕ × List Bool) ↦
        q.2.2.getD (q.1.1.1.1 +
          ((List.range q.1.1.1.1).filter fun i ↦ q.2.2.getD i false).length * q.1.1.1.1 +
          ((List.range q.1.1.1.1).filter fun i ↦ !((List.range (i + 1)).any fun w ↦
            q.1.1.2.getD ((q.1.2 - q.2.1 - 1) * q.1.1.1.1 + w) false &&
              resEdgeState q.1.1.1.1 q.1.1.1.2 q.2.2 w
                (((List.range q.1.1.1.1).filter fun t ↦ q.2.2.getD t false).length))).length)
          false) :=
    pgetD hstate (padd (padd hN (pmul hcur hN)) hu)
  let encIdx := encodeProdList enc unaryUnit
  let pfstIdx : ComputableInPolyTime encIdx enc Prod.fst := pfst
  let psndIdx : ComputableInPolyTime encIdx unaryUnit Prod.snd := psnd
  have hidxRev := padd (padd (pfstIdx.comp hN) (pmul (pfstIdx.comp hcur) (pfstIdx.comp hN)))
    (pfstIdx.comp hu)
  have hidxFwd := padd (padd (pfstIdx.comp hN) (pmul (pfstIdx.comp hu) (pfstIdx.comp hN)))
    (pfstIdx.comp hcur)
  have hgetIdx := pgetD (pfstIdx.comp hstate) psndIdx
  have hbody := ComputableInPolyTime.ite (plt psndIdx (pfstIdx.comp hN))
    (plt psndIdx (pfstIdx.comp hu))
    (ComputableInPolyTime.ite (pfstIdx.comp hrev)
      (ComputableInPolyTime.ite (peq psndIdx hidxRev) (pconst false) hgetIdx)
      (ComputableInPolyTime.ite (peq psndIdx hidxFwd) (pconst true) hgetIdx))
  exact ((padd hN (pmul hN hN)).build_bool_list hbody).of_eq fun _ ↦ rfl

private def backtrackFlow (N : ℕ) (cap flow layers : List Bool) (d : ℕ) : List Bool :=
  let initSt := (List.replicate 1 true ++ List.replicate (N - 1) false) ++ flow
  let finalSt := iterUnary (fun q ↦
    backtrackStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
    (fun _ ↦ initSt) (((N, cap), layers), d) d
  (List.range (N * N)).map fun idx ↦ finalSt.getD (N + idx) false

private lemma polyTime_backtrackFlow :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList
          (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
            (id : List Bool → List Bool))
          (id : List Bool → List Bool))
        unaryUnit)
      (id : List Bool → List Bool)
      (fun x : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ ↦
        backtrackFlow x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) := by
  let enc := encodeProdList
    (encodeProdList
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (id : List Bool → List Bool))
    unaryUnit
  let encIn := encodeProdList
    (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool))
    unaryUnit
  have hN : ComputableInPolyTime enc unaryUnit (fun x ↦ x.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp pfst))
  have hcap : ComputableInPolyTime enc (id : List Bool → List Bool) (fun x ↦ x.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hflow : ComputableInPolyTime enc (id : List Bool → List Bool) (fun x ↦ x.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hlayers : ComputableInPolyTime enc (id : List Bool → List Bool) (fun x ↦ x.1.2) :=
    pfst.comp psnd
  have hd : ComputableInPolyTime enc unaryUnit (fun x ↦ x.2) := psnd
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun x : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ ↦
        (List.replicate 1 true ++ List.replicate (x.1.1.1.1 - 1) false) ++ x.1.1.2) :=
    polyTime_list_append
      (polyTime_list_append (pconst [true])
        (polyTime_list_replicate (psub hN (pconst 1)) (pconst false)))
      hflow
  have hproj : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (encodeProdList encIn (encodeProdList unaryUnit (id : List Bool → List Bool)))
      (fun q : (((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × ℕ) × List Bool ↦
        ((((q.1.1.1.1.1.1, q.1.1.1.1.1.2), q.1.1.1.2), q.1.1.2), (q.1.2, q.2))) :=
    ((((((pfst.comp pfst).comp hN).prodMk ((pfst.comp pfst).comp hcap)).prodMk
      ((pfst.comp pfst).comp hlayers)).prodMk ((pfst.comp pfst).comp hd)).prodMk
      ((pfst.comp psnd).prodMk psnd))
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun q : (((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × ℕ) × List Bool ↦
        backtrackStep q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2) :=
    (hproj.comp polyTime_backtrackStep).of_eq fun _ ↦ rfl
  have hiter := hd.iterate_unary hinit hstep
    (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X + Polynomial.X * Polynomial.X)
    fun x j _ ↦ by
      have hNle : x.1.1.1.1 ≤ (enc x).length := by
        simp only [enc, length_encodeProdList, length_unaryUnit]; omega
      have hflen : x.1.1.2.length ≤ (enc x).length := by
        simp only [enc, length_encodeProdList, id_eq]; omega
      cases j with
      | zero =>
        rw [iterUnary_zero]
        simp only [List.length_append, List.length_replicate, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have hlin : 1 + (x.1.1.1.1 - 1) + x.1.1.2.length ≤ 1 + 2 * (enc x).length := by omega
        nlinarith
      | succ k =>
        rw [iterUnary_succ]
        simp only [backtrackStep, List.length_map, List.length_range, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        nlinarith [hNle]
  have hiter_eq : ∀ (x : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ) (k : ℕ),
      iterUnary (fun q : (((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × ℕ) × List Bool ↦
        backtrackStep q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
        (fun x ↦ (List.replicate 1 true ++ List.replicate (x.1.1.1.1 - 1) false) ++ x.1.1.2)
        x k =
      iterUnary (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × ℕ) × List Bool ↦
        backtrackStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
        (fun _ ↦ (List.replicate 1 true ++ List.replicate (x.1.1.1.1 - 1) false) ++ x.1.1.2)
        (((x.1.1.1.1, x.1.1.1.2), x.1.2), x.2) k := by
    intro x k; induction k with
    | zero => rw [iterUnary_zero, iterUnary_zero]
    | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]
  exact ((pmul hN hN).build_bool_list (pgetD (pfst.comp hiter) (padd (pfst.comp hN) psnd))).of_eq
    fun x ↦ by
      dsimp only [Function.comp_apply, backtrackFlow]
      simp only [hiter_eq x x.2]

private def augmentStep (N : ℕ) (cap flow : List Bool) : List Bool :=
  let layers := bfsLayers N cap flow
  if layers.getD (N * N + 1) false then
    backtrackFlow N cap flow layers (augDist N layers)
  else flow

private lemma polyTime_augmentStep :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
          (id : List Bool → List Bool))
        unaryUnit)
      (id : List Bool → List Bool)
      (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦
        augmentStep q.1.1.1 q.1.1.2 q.1.2) := by
  let enc := encodeProdList
    (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool))
    unaryUnit
  have hN : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1) := pfst.comp (pfst.comp pfst)
  have hcap : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hflow : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have hlayers : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ bfsLayers q.1.1.1 q.1.1.2 q.1.2) :=
    pfst.comp polyTime_bfsLayers
  have hcond := pgetD hlayers (padd (pmul hN hN) (pconst 1))
  have hd := polyTime_augDist hN hlayers
  have hbt := ((((hN.prodMk hcap).prodMk hflow).prodMk hlayers).prodMk hd).comp
    polyTime_backtrackFlow
  exact (ComputableInPolyTime.ite hcond hbt hflow).of_eq fun _ ↦ rfl

private def unitMaxFlowMatrix (N : ℕ) (cap : List Bool) : List Bool :=
  iterUnary (fun q : ((ℕ × List Bool) × ℕ) × List Bool ↦
    augmentStep q.1.1.1 q.1.1.2 q.2)
    (fun p ↦ List.replicate (p.1 * p.1) false) (N, cap) N

private def unitMaxFlowVal (N : ℕ) (cap : List Bool) : ℕ :=
  let flow := unitMaxFlowMatrix N cap
  ((List.range N).filter fun v ↦ flow.getD v false).length

private lemma polyTime_unitMaxFlowVal :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
      (fun p : ℕ × List Bool ↦ unitMaxFlowVal p.1 p.2) := by
  let enc := encodeProdList unaryUnit (id : List Bool → List Bool)
  have hN : ComputableInPolyTime enc unaryUnit Prod.fst := pfst
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × List Bool ↦ List.replicate (p.1 * p.1) false) :=
    polyTime_list_replicate (pmul hN hN) (pconst false)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun q : ((ℕ × List Bool) × ℕ) × List Bool ↦
        augmentStep q.1.1.1 q.1.1.2 q.2) :=
    ((((pfst.comp pfst).prodMk psnd).prodMk (pfst.comp psnd)).comp polyTime_augmentStep).of_eq
      fun _ ↦ rfl
  have hmat : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × List Bool ↦ unitMaxFlowMatrix p.1 p.2) := by
    refine (hN.iterate_unary hinit hstep (Polynomial.X * Polynomial.X) fun p j _ ↦ ?_).of_eq
      fun _ ↦ rfl
    have hNle : p.1 ≤ (enc p).length := by simp [enc, length_encodeProdList, length_unaryUnit]
    have hlen : ∀ k,
        (iterUnary (fun q : ((ℕ × List Bool) × ℕ) × List Bool ↦
          augmentStep q.1.1.1 q.1.1.2 q.2)
          (fun p ↦ List.replicate (p.1 * p.1) false) p k).length = p.1 * p.1 := by
      intro k; induction k with
      | zero => rw [iterUnary_zero]; simp
      | succ k ihk =>
        rw [iterUnary_succ]; dsimp only [augmentStep]
        split_ifs
        · simp [backtrackFlow]
        · exact ihk
    rw [hlen j]
    simpa [Polynomial.eval_mul, Polynomial.eval_X] using Nat.mul_le_mul hNle hNle
  exact (hN.count_lt (pgetD (pfst.comp hmat) psnd)).of_eq fun _ ↦ rfl

private lemma flip_netOut_delta {N : ℕ} (p q : Fin N) (_hpq : p ≠ q)
    (fl fl' : Fin N → Fin N → Bool) (val : Bool)
    (hfl : ∀ a b, fl' a b = if a = p ∧ b = q then val else fl a b)
    (hcur : fl p q = !val) (x : Fin N) :
    ((({w : Fin N | fl' x w = true}).ncard : ℤ) - (({u : Fin N | fl' u x = true}).ncard : ℤ)) =
      ((({w : Fin N | fl x w = true}).ncard : ℤ) - (({u : Fin N | fl u x = true}).ncard : ℤ)) +
        (if val then (if x = p then 1 else 0) - (if x = q then 1 else 0)
         else (if x = q then 1 else 0) - (if x = p then 1 else 0)) := by
  classical
  simp only [ncard_setOf_eq_sum]
  have hout : (∑ w : Fin N, (if fl' x w then (1 : ℤ) else 0)) -
      (∑ w : Fin N, (if fl x w then (1 : ℤ) else 0)) =
      if x = p then (if val then 1 else -1) else 0 := by
    by_cases hxp : x = p
    · rw [hxp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]
      have hrest : ∑ w ∈ Finset.univ.erase q, (if fl' p w then (1 : ℤ) else 0) =
          ∑ w ∈ Finset.univ.erase q, (if fl p w then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun w hw ↦ by
          have hwq : w ≠ q := (Finset.mem_erase.mp hw).1
          simp [hfl p w, hwq]
      have hpq_eq : fl' p q = val := by simp [hfl p q]
      rw [hrest, hpq_eq, hcur]
      cases val <;> simp
    · have hsum : ∑ w : Fin N, (if fl' x w then (1 : ℤ) else 0) =
          ∑ w : Fin N, (if fl x w then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun w _ ↦ by simp [hfl x w, hxp]
      simp [hsum, hxp]
  have hin : (∑ u : Fin N, (if fl' u x then (1 : ℤ) else 0)) -
      (∑ u : Fin N, (if fl u x then (1 : ℤ) else 0)) =
      if x = q then (if val then 1 else -1) else 0 := by
    by_cases hxq : x = q
    · rw [hxq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
      have hrest : ∑ u ∈ Finset.univ.erase p, (if fl' u q then (1 : ℤ) else 0) =
          ∑ u ∈ Finset.univ.erase p, (if fl u q then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun u hu ↦ by
          have hup : u ≠ p := (Finset.mem_erase.mp hu).1
          simp [hfl u q, hup]
      have hpq_eq : fl' p q = val := by simp [hfl p q]
      rw [hrest, hpq_eq, hcur]
      cases val <;> simp
    · have hsum : ∑ u : Fin N, (if fl' u x then (1 : ℤ) else 0) =
          ∑ u : Fin N, (if fl u x then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by simp [hfl u x, hxq]
      simp [hsum, hxq]
  push_cast
  cases val <;> simp at hout hin ⊢ <;> split_ifs at hout hin ⊢ <;> omega

private lemma backtrackFlow_spec {N : ℕ} (hN : 2 ≤ N) {cap flow : List Bool}
    (hflen : flow.length = N * N)
    (hcap : ∀ u v : Fin N, flow.getD (u.1 * N + v.1) false = true →
      cap.getD (u.1 * N + v.1) false = true)
    (hdiag : ∀ u : Fin N, flow.getD (u.1 * N + u.1) false = false)
    (hin0 : ∀ v : Fin N, flow.getD (v.1 * N + 0) false = false)
    (hcons : ∀ v : Fin N, v.1 ≠ 0 → v.1 ≠ 1 →
      ({w : Fin N | flow.getD (v.1 * N + w.1) false = true}).ncard =
        ({u : Fin N | flow.getD (u.1 * N + v.1) false = true}).ncard)
    (ht : (bfsLayers N cap flow).getD (N * N + 1) false = true) :
    let layers := bfsLayers N cap flow
    let d := augDist N layers
    let flow' := backtrackFlow N cap flow layers d
    flow'.length = N * N ∧
      (∀ u v : Fin N, flow'.getD (u.1 * N + v.1) false = true →
        cap.getD (u.1 * N + v.1) false = true) ∧
      (∀ u : Fin N, flow'.getD (u.1 * N + u.1) false = false) ∧
      (∀ v : Fin N, flow'.getD (v.1 * N + 0) false = false) ∧
      (∀ v : Fin N, v.1 ≠ 0 → v.1 ≠ 1 →
        ({w : Fin N | flow'.getD (v.1 * N + w.1) false = true}).ncard =
          ({u : Fin N | flow'.getD (u.1 * N + v.1) false = true}).ncard) ∧
      ({w : Fin N | flow'.getD (0 * N + w.1) false = true}).ncard =
        ({w : Fin N | flow.getD (0 * N + w.1) false = true}).ncard + 1 := by
  classical
  let layers := bfsLayers N cap flow
  let d := augDist N layers
  obtain ⟨_, hget⟩ := bfsLayers_getD N cap flow
  obtain ⟨hd1, hdN, hdt, hdprev⟩ := augDist_spec hN ht
  change 1 ≤ d at hd1
  change d ≤ N at hdN
  let fstep : ((((ℕ × List Bool) × List Bool) × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ backtrackStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2
  let initSt : List Bool := (List.replicate 1 true ++ List.replicate (N - 1) false) ++ flow
  let st : ℕ → List Bool := fun j ↦ iterUnary fstep (fun _ ↦ initSt) (((N, cap), layers), d) j
  let mat : List Bool → Fin N → Fin N → Bool := fun L u v ↦ L.getD (N + u.1 * N + v.1) false
  let f0 : Fin N → Fin N → Bool := fun u v ↦ flow.getD (u.1 * N + v.1) false
  let s0 : Fin N := ⟨0, by omega⟩
  let t1 : Fin N := ⟨1, by omega⟩
  let netOut : (Fin N → Fin N → Bool) → Fin N → ℤ := fun fl x ↦
    (({w : Fin N | fl x w = true}).ncard : ℤ) - (({u : Fin N | fl u x = true}).ncard : ℤ)
  have hInv : ∀ j ≤ d, ∃ cur : Fin N,
      (st j).length = N + N * N ∧
      (∀ idx < N, (st j).getD idx false = decide (idx < cur.1)) ∧
      layers.getD ((d - j) * N + cur.1) false = true ∧
      (0 < d - j → layers.getD ((d - j - 1) * N + cur.1) false = false) ∧
      (∀ u v : Fin N, mat (st j) u v = true → cap.getD (u.1 * N + v.1) false = true) ∧
      (∀ u : Fin N, mat (st j) u u = false) ∧
      (∀ v : Fin N, mat (st j) v s0 = false) ∧
      (∀ x : Fin N,
        netOut (mat (st j)) x =
          netOut f0 x + (if x = cur then 1 else 0) - (if x = t1 then 1 else 0)) ∧
      (∀ a b : Fin N, 0 < d - j →
        layers.getD ((d - j - 1) * N + a.1) false = true →
        mat (st j) a b = f0 a b ∧ mat (st j) b a = f0 b a) := by
    intro j hj
    induction j with
    | zero =>
      have hmat0 : ∀ u v : Fin N, mat (st 0) u v = f0 u v := fun u v ↦ by
        dsimp only [mat, st, initSt, f0]
        rw [iterUnary_zero, getD_append_right _ _ _ (by simp; omega)]
        have hlen1 : (List.replicate 1 true ++ List.replicate (N - 1) false).length = N := by
          simp; omega
        rw [hlen1, show N + u.1 * N + v.1 - N = u.1 * N + v.1 by omega]
      refine ⟨t1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [st, initSt, hflen]; omega
      · intro idx hidx
        by_cases h0 : idx = 0
        · subst h0; simp [st, initSt, t1]
        · dsimp only [st, initSt]
          rw [iterUnary_zero, getD_append_left _ _ _ (by simp; omega),
            getD_append_right _ _ _ (by simp; omega)]
          simp only [List.length_replicate, t1, decide_eq_false (by omega : ¬ idx < 1)]
          exact getD_replicate (N - 1) false false (by omega)
      · simpa [t1] using hdt
      · intro _; simpa [t1] using hdprev
      · intro u v huv; rw [hmat0 u v] at huv; exact hcap u v huv
      · intro u; rw [hmat0 u u]; exact hdiag u
      · intro v; rw [hmat0 v s0]; exact hin0 v
      · intro x
        have heq : mat (st 0) = f0 := by ext u v; exact hmat0 u v
        rw [heq]; ring
      · intro a b _ _; exact ⟨hmat0 a b, hmat0 b a⟩
    | succ j ih =>
      obtain ⟨cur, hlen, hcurBits, hLcur, hLprev, hmcap, hmdiag, hmin0, hmnet, hmagree⟩ :=
        ih (by omega)
      have hdj_pos : 0 < d - j := by omega
      have hcur_eq : ((List.range N).filter fun i ↦ (st j).getD i false).length = cur.1 := by
        have hflt : (List.range N).filter (fun i ↦ (st j).getD i false) = List.range cur.1 := by
          have hpref : List.range N = List.range cur.1 ++ (List.range N).drop cur.1 := by
            conv_lhs =>
              rw [← List.take_append_drop cur.1 (List.range N), List.take_range,
                Nat.min_eq_left cur.2.le]
          rw [hpref, List.filter_append]
          have hL : (List.range cur.1).filter (fun i ↦ (st j).getD i false) = List.range cur.1 :=
            List.filter_eq_self.mpr fun i hi ↦ by
              rw [List.mem_range] at hi; rw [hcurBits i (hi.trans cur.2)]; simp [hi]
          have hR : ((List.range N).drop cur.1).filter (fun i ↦ (st j).getD i false) = [] :=
            List.filter_eq_nil_iff.mpr fun i hi ↦ by
              have hmem := List.mem_of_mem_drop hi
              rw [List.mem_range] at hmem
              have hge : cur.1 ≤ i := by
                obtain ⟨m, _, hgm⟩ := List.mem_iff_getElem.mp hi
                rw [List.getElem_drop, List.getElem_range] at hgm; omega
              rw [hcurBits i hmem]; simp [show ¬ i < cur.1 by omega]
          rw [hL, hR, List.append_nil]
        rw [hflt, List.length_range]
      let k := d - j - 1
      have hkd : k + 1 = d - j := by omega
      have hkN : k + 1 ≤ N := by dsimp only [k]; omega
      have hreach_cur : bfsReach N cap flow (k + 1) cur.1 = true := by
        rw [← hget (k + 1) hkN cur.1 cur.2, hkd]; exact hLcur
      have hreach_prev : bfsReach N cap flow k cur.1 = false := by
        rw [← hget k (by omega) cur.1 cur.2]; exact hLprev hdj_pos
      have hrc' := hreach_cur
      rw [bfsReach, hreach_prev, Bool.false_or, List.any_eq_true] at hrc'
      obtain ⟨u0, hu0, hu0_reach⟩ := hrc'
      rw [List.mem_range] at hu0
      rw [Bool.and_eq_true] at hu0_reach
      have hu0_layer : layers.getD (k * N + u0) false = true := by
        rw [hget k (by omega) u0 hu0]; exact hu0_reach.1
      have hres_agree : resEdgeState N cap (st j) u0 cur.1 = true := by
        obtain ⟨hag1, hag2⟩ := hmagree ⟨u0, hu0⟩ cur hdj_pos hu0_layer
        dsimp only [mat, f0] at hag1 hag2
        have hu0r := hu0_reach.2
        dsimp only [resEdge] at hu0r
        dsimp only [resEdgeState]
        rw [hag1, hag2]
        exact hu0r
      have hexU : ∃ w < N, layers.getD (k * N + w) false &&
          resEdgeState N cap (st j) w cur.1 = true :=
        ⟨u0, hu0, by rw [hu0_layer, hres_agree]; rfl⟩
      let u_nat := ((List.range N).filter fun i ↦ !((List.range (i + 1)).any fun w ↦
        layers.getD (k * N + w) false && resEdgeState N cap (st j) w cur.1)).length
      obtain ⟨hu_lt, hu_pred, _⟩ :=
        minLt_spec N (fun w ↦ layers.getD (k * N + w) false &&
          resEdgeState N cap (st j) w cur.1) hexU
      simp only [Bool.and_eq_true] at hu_pred
      let u : Fin N := ⟨u_nat, hu_lt⟩
      have hu_layer : layers.getD (k * N + u.1) false = true := hu_pred.1
      have hu_res_st : resEdgeState N cap (st j) u.1 cur.1 = true := hu_pred.2
      have hres_u0 : resEdge N cap flow u.1 cur.1 = true := by
        obtain ⟨hag1, hag2⟩ := hmagree u cur hdj_pos hu_layer
        dsimp only [mat, f0] at hag1 hag2
        have hur := hu_res_st
        dsimp only [resEdgeState] at hur
        dsimp only [resEdge]
        rw [← hag1, ← hag2]
        exact hur
      have hucur_ne : u ≠ cur := fun h ↦ by
        have := hLprev hdj_pos; rw [← h, ← hkd] at this
        exact Bool.noConfusion (hu_layer.symm.trans this)
      have hcur_ne0 : cur ≠ s0 := fun h ↦ by
        have h0 : bfsReach N cap flow 0 cur.1 = false := by
          by_contra htr
          have htrue : bfsReach N cap flow 0 cur.1 = true :=
            Bool.eq_true_of_not_eq_false htr
          have hmon := bfsReach_mono (Nat.zero_le k) htrue
          rw [← hget k (by omega) cur.1 cur.2] at hmon
          exact Bool.noConfusion (hmon.symm.trans (hLprev hdj_pos))
        subst h; simp [bfsReach, s0] at h0
      have hst_next : st (j + 1) = backtrackStep N cap layers d j (st j) := iterUnary_succ _ _ _ j
      have hstep_len : (st (j + 1)).length = N + N * N := by
        simp [hst_next, backtrackStep]
      have hstep_bits : ∀ idx < N, (st (j + 1)).getD idx false = decide (idx < u.1) := by
        intro idx hidx
        have hidx' : idx < N + N * N := by nlinarith
        rw [hst_next]
        dsimp only [backtrackStep]
        rw [getD_map_range (N + N * N) _ false hidx', hcur_eq]
        simp only [hidx, decide_true, ↓reduceIte]
        rfl
      have hmat_next : ∀ a b : Fin N, mat (st (j + 1)) a b =
          if mat (st j) cur u then (if a = cur ∧ b = u then false else mat (st j) a b)
          else (if a = u ∧ b = cur then true else mat (st j) a b) := by
        intro a b
        have hidx : N + a.1 * N + b.1 < N + N * N := by nlinarith [a.2, b.2]
        dsimp only [mat]
        rw [hst_next]
        dsimp only [backtrackStep]
        rw [getD_map_range (N + N * N) _ false hidx, hcur_eq]
        have hu_eq : ((List.range N).filter fun i ↦ !((List.range (i + 1)).any fun w ↦
            layers.getD ((d - j - 1) * N + w) false &&
              resEdgeState N cap (st j) w cur.1)).length = u.1 := rfl
        rw [hu_eq]
        have hnotlt : ¬ N + a.1 * N + b.1 < N := by omega
        have hEq1 : (N + a.1 * N + b.1 = N + cur.1 * N + u.1) ↔ a = cur ∧ b = u := by
          constructor
          · intro h
            have h' : a.1 * N + b.1 = cur.1 * N + u.1 := by omega
            obtain ⟨h1, h2⟩ := mul_add_inj b.2 u.2 h'
            exact ⟨Fin.ext h1, Fin.ext h2⟩
          · rintro ⟨rfl, rfl⟩; rfl
        have hEq2 : (N + a.1 * N + b.1 = N + u.1 * N + cur.1) ↔ a = u ∧ b = cur := by
          constructor
          · intro h
            have h' : a.1 * N + b.1 = u.1 * N + cur.1 := by omega
            obtain ⟨h1, h2⟩ := mul_add_inj b.2 cur.2 h'
            exact ⟨Fin.ext h1, Fin.ext h2⟩
          · rintro ⟨rfl, rfl⟩; rfl
        simp only [hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq, hEq1, hEq2]
      refine ⟨u, hstep_len, hstep_bits, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [show d - (j + 1) = k by omega] using hu_layer
      · intro hkpos
        rw [show d - (j + 1) - 1 = k - 1 by omega]
        by_contra htr
        have htr_eq : layers.getD ((k - 1) * N + u.1) false = true := by
          rw [← show d - (j + 1) - 1 = k - 1 by omega]
          exact Bool.eq_true_of_not_eq_false htr
        have htr' : bfsReach N cap flow (k - 1) u.1 = true := by
          rw [← hget (k - 1) (by omega) u.1 u.2]
          exact htr_eq
        have hcur_k : bfsReach N cap flow k cur.1 = true := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkpos
          rw [show k = m + 1 by omega, bfsReach]
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
          exact Or.inr ⟨u.1, u.2, by simpa [show m = k - 1 by omega] using htr', hres_u0⟩
        rw [← hget k (by omega) cur.1 cur.2] at hcur_k
        exact Bool.noConfusion (hcur_k.symm.trans (hLprev hdj_pos))
      · intro a b hab
        rw [hmat_next a b] at hab
        by_cases hrev : mat (st j) cur u = true
        · simp only [hrev, ↓reduceIte] at hab
          by_cases hc : a = cur ∧ b = u
          · simp [hc] at hab
          · simp only [hc, ↓reduceIte] at hab
            exact hmcap a b hab
        · have hrevF : mat (st j) cur u = false := Bool.eq_false_iff.mpr hrev
          by_cases hc : a = u ∧ b = cur
          · have hres' := hu_res_st
            dsimp only [resEdgeState] at hres'
            have hrevF' : (st j).getD (N + cur.1 * N + u.1) false = false := hrevF
            rw [hrevF', Bool.or_false, Bool.and_eq_true] at hres'
            rw [hc.1, hc.2]
            exact hres'.1
          · simp only [hrevF, Bool.false_eq_true, hc, ↓reduceIte] at hab
            exact hmcap a b hab
      · intro a
        rw [hmat_next a a]
        split_ifs with hrev h1 h2
        · rfl
        · exact hmdiag a
        · exact (hucur_ne (h2.1.symm.trans h2.2)).elim
        · exact hmdiag a
      · intro v
        rw [hmat_next v s0]
        split_ifs with hrev h1 h2
        · rfl
        · exact hmin0 v
        · exact (hcur_ne0 h2.2.symm).elim
        · exact hmin0 v
      · intro x
        have hih := hmnet x
        by_cases hrev : mat (st j) cur u = true
        · have hdelta := flip_netOut_delta cur u hucur_ne.symm (mat (st j)) (mat (st (j + 1))) false
            (fun a b ↦ by rw [hmat_next a b]; simp [hrev]) (by simp [hrev]) x
          dsimp only [netOut] at hih hdelta ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hdelta
          rw [hdelta, hih]; ring
        · have hrevF : mat (st j) cur u = false := Bool.eq_false_iff.mpr hrev
          by_cases hfwd : mat (st j) u cur = true
          · exfalso
            have hres' := hu_res_st
            dsimp only [resEdgeState] at hres'
            have hrevF' : (st j).getD (N + cur.1 * N + u.1) false = false := hrevF
            have hfwd' : (st j).getD (N + u.1 * N + cur.1) false = true := hfwd
            rw [hrevF', hfwd'] at hres'
            simp at hres'
          · have hfwdF : mat (st j) u cur = false := Bool.eq_false_iff.mpr hfwd
            have hdelta := flip_netOut_delta u cur hucur_ne (mat (st j)) (mat (st (j + 1))) true
              (fun a b ↦ by rw [hmat_next a b]; simp [hrevF]) (by simp [hfwdF]) x
            dsimp only [netOut] at hih hdelta ⊢
            simp only [↓reduceIte] at hdelta
            rw [hdelta, hih]; ring
      · intro a b hk2 ha
        have hne_u : a ≠ u := fun heq ↦ by
          rw [heq] at ha
          have hkpos : 0 < k := by omega
          have htr : bfsReach N cap flow (k - 1) u.1 = true := by
            rw [← hget (k - 1) (by omega) u.1 u.2]
            simpa [show d - (j + 1) - 1 = k - 1 by omega] using ha
          have hcur_k : bfsReach N cap flow k cur.1 = true := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkpos
            rw [show k = m + 1 by omega, bfsReach]
            simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
            exact Or.inr ⟨u.1, u.2, by simpa [show m = k - 1 by omega] using htr, hres_u0⟩
          rw [← hget k (by omega) cur.1 cur.2] at hcur_k
          exact Bool.noConfusion (hcur_k.symm.trans (hLprev hdj_pos))
        have hne_cur : a ≠ cur := fun heq ↦ by
          rw [heq] at ha
          have hmon := bfsReach_mono (by omega : d - (j + 1) - 1 ≤ k) (by
            rw [← hget (d - (j + 1) - 1) (by omega) cur.1 cur.2]; exact ha)
          rw [← hget k (by omega) cur.1 cur.2] at hmon
          exact Bool.noConfusion (hmon.symm.trans (hLprev hdj_pos))
        have hag1 := hmagree a b hdj_pos (by
          rw [hget k (by omega) a.1 a.2]
          exact bfsReach_mono (by omega : d - (j + 1) - 1 ≤ k) (by
            rw [← hget (d - (j + 1) - 1) (by omega) a.1 a.2]; exact ha))
        have h1 : ¬ (a = cur ∧ b = u) := fun h ↦ hne_cur h.1
        have h2 : ¬ (a = u ∧ b = cur) := fun h ↦ hne_u h.1
        have h3 : ¬ (b = cur ∧ a = u) := fun h ↦ hne_u h.2
        have h4 : ¬ (b = u ∧ a = cur) := fun h ↦ hne_cur h.2
        rw [hmat_next a b, hmat_next b a]
        simp only [h1, h2, h3, h4, ↓reduceIte, ite_self]
        exact hag1
  obtain ⟨curd, _, _, hLd, _, hmcap, hmdiag, hmin0, hmnet, _⟩ := hInv d le_rfl
  have hcurd0 : curd = s0 := by
    have hr0 : bfsReach N cap flow 0 curd.1 = true := by
      rw [← hget 0 (Nat.zero_le N) curd.1 curd.2]; simpa using hLd
    simp only [bfsReach, decide_eq_true_eq] at hr0
    exact Fin.ext hr0
  let flow' := backtrackFlow N cap flow layers d
  have hget' : ∀ u v : Fin N, flow'.getD (u.1 * N + v.1) false = mat (st d) u v := fun u v ↦ by
    have hidx : u.1 * N + v.1 < N * N := by nlinarith [u.2, v.2]
    simp only [flow', backtrackFlow, getD_map_range (N * N) _ false hidx]
    simp only [mat, st, add_assoc]
    rfl
  refine ⟨by simp [backtrackFlow], fun u v h ↦ ?_, fun u ↦ ?_, fun v ↦ ?_,
    fun v hv0 hv1 ↦ ?_, ?_⟩
  · rw [hget' u v] at h; exact hmcap u v h
  · rw [hget' u u]; exact hmdiag u
  · rw [show (0 : ℕ) = s0.1 from rfl, hget' v s0]; exact hmin0 v
  · have hnet := hmnet v
    have hv_ne0 : v ≠ s0 := fun h ↦ hv0 (congrArg Fin.val h)
    have hv_ne1 : v ≠ t1 := fun h ↦ hv1 (congrArg Fin.val h)
    have hcv := hcons v hv0 hv1
    have hnet0 : netOut f0 v = 0 := by
      simp only [netOut, f0, hcv]; omega
    simp only [netOut, hcurd0, hv_ne0, hv_ne1, ↓reduceIte, hnet0, add_zero, sub_zero] at hnet
    have hout_eq : {w : Fin N | flow'.getD (v.1 * N + w.1) false = true} =
        {w : Fin N | mat (st d) v w = true} := by
      ext w; simp only [Set.mem_ofPred_eq, hget' v w]
    have hin_eq : {u : Fin N | flow'.getD (u.1 * N + v.1) false = true} =
        {u : Fin N | mat (st d) u v = true} := by
      ext u; simp only [Set.mem_ofPred_eq, hget' u v]
    rw [hout_eq, hin_eq]; omega
  · have hnet := hmnet s0
    have hs01 : s0 ≠ t1 := by simp [s0, t1, Fin.ext_iff]
    simp only [netOut, hcurd0, ↓reduceIte, hs01] at hnet
    have h0in' : {u : Fin N | mat (st d) u s0 = true} = ∅ := by
      ext u; simp [hmin0 u]
    have h0in : {u : Fin N | f0 u s0 = true} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      dsimp only [f0, s0]; rw [hin0 u]; decide
    rw [h0in', h0in, Set.ncard_empty] at hnet
    have hout_eq : {w : Fin N | flow'.getD (0 * N + w.1) false = true} =
        {w : Fin N | mat (st d) s0 w = true} := by
      ext w; simp only [Set.mem_ofPred_eq]; rw [show (0 : ℕ) = s0.1 from rfl, hget' s0 w]
    have hout0_eq : {w : Fin N | flow.getD (0 * N + w.1) false = true} =
        {w : Fin N | f0 s0 w = true} := by
      ext w; simp only [Set.mem_ofPred_eq, f0, s0, zero_mul]
    rw [hout_eq, hout0_eq]; omega

private lemma unitMaxFlowMatrix_spec {N : ℕ} (hN : 2 ≤ N) (cap : List Bool) :
    let flowL := unitMaxFlowMatrix N cap
    let flowFn : Fin N → Fin N → Bool := fun u v ↦ flowL.getD (u.1 * N + v.1) false
    let capFn : Fin N → Fin N → Bool := fun u v ↦ cap.getD (u.1 * N + v.1) false
    let s0 : Fin N := ⟨0, by omega⟩
    let t1 : Fin N := ⟨1, by omega⟩
    IsUnitFlow capFn flowFn s0 t1 ∧
      (∀ v : Fin N, flowFn v s0 = false) ∧
      (unitMaxFlowVal N cap : ℤ) = unitFlowValue flowFn s0 ∧
      ∃ S : Set (Fin N), s0 ∈ S ∧ t1 ∉ S ∧
        (unitMaxFlowVal N cap : ℤ) = (unitSTCutCap capFn S : ℤ) := by
  classical
  let step : ((ℕ × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ augmentStep q.1.1.1 q.1.1.2 q.2
  let mat : ℕ → List Bool := fun r ↦ iterUnary step (fun p ↦ List.replicate (p.1 * p.1) false)
    (N, cap) r
  have hInv : ∀ r ≤ N,
      (mat r).length = N * N ∧
      (∀ u v : Fin N, (mat r).getD (u.1 * N + v.1) false = true →
        cap.getD (u.1 * N + v.1) false = true) ∧
      (∀ u : Fin N, (mat r).getD (u.1 * N + u.1) false = false) ∧
      (∀ v : Fin N, (mat r).getD (v.1 * N + 0) false = false) ∧
      (∀ v : Fin N, v.1 ≠ 0 → v.1 ≠ 1 →
        ({w : Fin N | (mat r).getD (v.1 * N + w.1) false = true}).ncard =
          ({u : Fin N | (mat r).getD (u.1 * N + v.1) false = true}).ncard) ∧
      ((bfsLayers N cap (mat r)).getD (N * N + 1) false = false ∨
        r ≤ ({w : Fin N | (mat r).getD (0 * N + w.1) false = true}).ncard) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨by simp [mat], fun u v h ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun v _ _ ↦ ?_, Or.inr ?_⟩
      · simp [mat] at h
      · simp [mat]
      · simp [mat]
      · simp [mat]
      · exact Nat.zero_le _
    | succ r ih =>
      obtain ⟨hlen, hcap, hdiag, hin0, hcons, hsat⟩ := ih (by omega)
      have hnext : mat (r + 1) = augmentStep N cap (mat r) := iterUnary_succ _ _ _ r
      dsimp only [augmentStep] at hnext
      by_cases ht : (bfsLayers N cap (mat r)).getD (N * N + 1) false = true
      · simp only [ht, ↓reduceIte] at hnext
        rcases hsat with hfalse | hge
        · exact absurd (hfalse.symm.trans ht) (by decide)
        · obtain ⟨hl', hc', hd', hi0', hcn', hval'⟩ :=
            backtrackFlow_spec hN hlen hcap hdiag hin0 hcons ht
          rw [← hnext] at hl' hc' hd' hi0' hcn' hval'
          refine ⟨hl', hc', hd', hi0', hcn', Or.inr (by omega)⟩
      · have hfalse : (bfsLayers N cap (mat r)).getD (N * N + 1) false = false :=
          Bool.eq_false_iff.mpr ht
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hnext
        rw [hnext]
        exact ⟨hlen, hcap, hdiag, hin0, hcons, Or.inl hfalse⟩
  obtain ⟨hlen, hcap, hdiag, hin0, hcons, hsat⟩ := hInv N le_rfl
  let flowL := unitMaxFlowMatrix N cap
  have hflowL : flowL = mat N := rfl
  let s0 : Fin N := ⟨0, by omega⟩
  let t1 : Fin N := ⟨1, by omega⟩
  have hno_aug : (bfsLayers N cap flowL).getD (N * N + 1) false = false := by
    rw [hflowL]
    rcases hsat with hfalse | hge
    · exact hfalse
    · exfalso
      have hsub :
          {w : Fin N | (mat N).getD (0 * N + w.1) false = true} ⊆ ({s0} : Set (Fin N))ᶜ := by
        intro w hw hws
        rw [Set.mem_singleton_iff] at hws
        subst hws
        have hd0 := hdiag s0
        simp only [s0, zero_mul] at hw hd0
        exact Bool.noConfusion (hd0.symm.trans hw)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin] at hle
      omega
  let flowFn : Fin N → Fin N → Bool := fun u v ↦ flowL.getD (u.1 * N + v.1) false
  let capFn : Fin N → Fin N → Bool := fun u v ↦ cap.getD (u.1 * N + v.1) false
  have his : IsUnitFlow capFn flowFn s0 t1 := by
    refine ⟨fun u v h ↦ hcap u v h, fun v hv0 hv1 ↦ ?_⟩
    exact hcons v (fun h ↦ hv0 (Fin.ext h)) (fun h ↦ hv1 (Fin.ext h))
  have hin0_fn : ∀ v : Fin N, flowFn v s0 = false := fun v ↦ hin0 v
  have hval_eq : (unitMaxFlowVal N cap : ℤ) = unitFlowValue flowFn s0 := by
    have hcnt : unitMaxFlowVal N cap = ({w : Fin N | flowFn s0 w = true}).ncard := by
      simp only [unitMaxFlowVal, flowFn, s0, zero_mul, zero_add]
      exact count_range_ncard N (fun v ↦ flowL.getD v false)
        {w : Fin N | flowL.getD w.1 false = true} fun _ ↦ Iff.rfl
    have hin_empty : {u : Fin N | flowFn u s0 = true} = ∅ := by
      ext u; simp [hin0_fn u]
    rw [hcnt, unitFlowValue_def, hin_empty, Set.ncard_empty]
    simp
  let S : Set (Fin N) := {v : Fin N | (bfsLayers N cap flowL).getD (N * N + v.1) false = true}
  obtain ⟨_, hget⟩ := bfsLayers_getD N cap flowL
  have hs0_mem : s0 ∈ S := by
    change (bfsLayers N cap flowL).getD (N * N + s0.1) false = true
    rw [show s0.1 = 0 from rfl, hget N le_rfl 0 (by omega)]
    exact bfsReach_mono (Nat.zero_le N) (by simp [bfsReach])
  have ht1_nmem : t1 ∉ S := by
    change ¬((bfsLayers N cap flowL).getD (N * N + t1.1) false = true)
    rw [show t1.1 = 1 from rfl, hno_aug]; decide
  have hcut_eq : (unitMaxFlowVal N cap : ℤ) = (unitSTCutCap capFn S : ℤ) := by
    let pS : Fin N → Bool := fun v ↦ (bfsLayers N cap flowL).getD (N * N + v.1) false
    have hps : pS s0 = true := hs0_mem
    have hpt : pS t1 = false := by simpa [pS, t1] using hno_aug
    have hst : s0 ≠ t1 := by simp [s0, t1, Fin.ext_iff]
    rw [hval_eq, flow_cut_sum_eq flowFn hst his.2 pS hps hpt]
    have hsat_edge : ∀ u v : Fin N, pS u = true → pS v = false →
        (flowFn u v = capFn u v) ∧ flowFn v u = false := by
      intro u v hu hv
      have hu_reach : bfsReach N cap flowL N u.1 = true := by
        rw [← hget N le_rfl u.1 u.2]; exact hu
      have hu_prev : bfsReach N cap flowL (N - 1) u.1 = true :=
        bfsReach_self_eq N cap flowL u.2 hu_reach
      have hv_reach : bfsReach N cap flowL N v.1 = false := by
        rw [← hget N le_rfl v.1 v.2]; exact hv
      have hres_false : resEdge N cap flowL u.1 v.1 = false := by
        by_contra hres_true
        have hrt : resEdge N cap flowL u.1 v.1 = true :=
          Bool.eq_true_of_not_eq_false hres_true
        have hvn : bfsReach N cap flowL N v.1 = true := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ N)
          have hstep : bfsReach N cap flowL (m + 1) v.1 = true := by
            rw [bfsReach]
            simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
            exact Or.inr ⟨u.1, u.2, by simpa [show m = N - 1 by omega] using hu_prev, hrt⟩
          simpa [show m + 1 = N by omega] using hstep
        exact Bool.noConfusion (hvn.symm.trans hv_reach)
      simp only [resEdge, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false']
        at hres_false
      refine ⟨?_, hres_false.2⟩
      cases hc : capFn u v <;> cases hf : flowFn u v
      · rfl
      · have hcf := hcap u v (by dsimp only [flowFn] at hf; rw [← hflowL]; exact hf)
        dsimp only [capFn] at hc; rw [hc] at hcf; cases hcf
      · have h1 := hres_false.1
        dsimp only [capFn] at hc; dsimp only [flowFn] at hf
        rw [hc, hf] at h1; simp at h1
      · rfl
    have hsum1 : (∑ u : Fin N, ∑ v : Fin N,
        if pS u && !pS v && flowFn u v then (1 : ℤ) else 0) =
        ∑ u : Fin N, ∑ v : Fin N, if pS u && !pS v && capFn u v then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      cases hu : pS u <;> cases hv : pS v
      · simp
      · simp
      · simp [(hsat_edge u v hu hv).1]
      · simp
    have hsum2 : (∑ u : Fin N, ∑ v : Fin N,
        if pS u && !pS v && flowFn v u then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      cases hu : pS u <;> cases hv : pS v
      · simp
      · simp
      · simp [(hsat_edge u v hu hv).2]
      · simp
    have hcut : (unitSTCutCap capFn S : ℤ) =
        ∑ u : Fin N, ∑ v : Fin N, if pS u && !pS v && capFn u v then (1 : ℤ) else 0 := by
      have hp : ({p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∉ S ∧ capFn p.1 p.2 = true} : Set _) =
          {p : Fin N × Fin N | (pS p.1 && !pS p.2 && capFn p.1 p.2) = true} := by
        ext ⟨u, v⟩; simp [S, pS, and_assoc]
      rw [unitSTCutCap_def, hp, ncard_setOf_eq_sum]
      push_cast; rw [Fintype.sum_prod_type]
    rw [hsum1, hsum2, hcut]; omega
  exact ⟨his, hin0_fn, hval_eq, S, hs0_mem, ht1_nmem, hcut_eq⟩

/-- Polynomial-time unit-capacity Max-Flow / Min-Cut theorem on `Fin N`: there is a
polynomial-time algorithm computing the exact minimum `0/1` `s-t` edge cut capacity and
realizing it as the value of a feasible unit-capacity `s-t` flow. -/
theorem exists_polyTime_unitMaxFlow_minCut :
    ∃ alg : ℕ × List Bool → ℕ,
      ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit alg ∧
      ∀ (N : ℕ) (cap : List Bool) (hN : 2 ≤ N),
        let capFn : Fin N → Fin N → Bool := fun u v ↦ cap.getD (u.1 * N + v.1) false
        let s0 : Fin N := ⟨0, by omega⟩
        let t1 : Fin N := ⟨1, by omega⟩
        (∃ flow : Fin N → Fin N → Bool,
          IsUnitFlow capFn flow s0 t1 ∧ (alg (N, cap) : ℤ) = unitFlowValue flow s0) ∧
        (∃ S : Set (Fin N), s0 ∈ S ∧ t1 ∉ S ∧ alg (N, cap) = unitSTCutCap capFn S) ∧
        (∀ S : Set (Fin N), s0 ∈ S → t1 ∉ S → alg (N, cap) ≤ unitSTCutCap capFn S) := by
  refine ⟨fun p ↦ unitMaxFlowVal p.1 p.2, polyTime_unitMaxFlowVal, fun N cap hN ↦ ?_⟩
  obtain ⟨hflow, _, hval, S, hs0, ht1, hcut⟩ := unitMaxFlowMatrix_spec hN cap
  let capFn : Fin N → Fin N → Bool := fun u v ↦ cap.getD (u.1 * N + v.1) false
  let s0 : Fin N := ⟨0, by omega⟩
  let t1 : Fin N := ⟨1, by omega⟩
  have hle : ∀ T : Set (Fin N), s0 ∈ T → t1 ∉ T →
      unitMaxFlowVal N cap ≤ unitSTCutCap capFn T := fun T hsT htT ↦ by
    have hwd := unitFlowValue_le_unitSTCutCap (by simp [s0, t1, Fin.ext_iff] : s0 ≠ t1)
      hflow hsT htT
    dsimp only [capFn, s0] at *
    omega
  exact ⟨⟨_, hflow, hval⟩, ⟨S, hs0, ht1, by dsimp only; omega⟩, hle⟩

end UnitMaxFlowMinCut

end Papers.arxiv_2502_15982
