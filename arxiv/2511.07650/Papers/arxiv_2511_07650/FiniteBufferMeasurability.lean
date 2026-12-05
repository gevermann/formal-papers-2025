module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07650.FiniteBufferAdaptedness
public import TauCeti.Probability.Cdf

import Mathlib.MeasureTheory.Function.Floor

/-!
# Finite-Buffer Queue Measurability

Establishes joint, data, time, and promotion-CDF measurability for the discrete-event FIFO
$M_t/G/\text{cap}/(\text{cap}+\text{buf})$ simulator (`arXiv:2511.07650v2`, Section 4.2–4.3),
without introducing any global `MeasurableSpace` instances on internal simulator types:

- `measurable_fbLeftCount_data`: measurability in `(N0, V0srv, V0buf, μ, V)`.
- `measurable_fbLeftCountIic_prod`: joint `(t, ω)` measurability of the truncated left counts.
- `measurable_fbLeftCount_time`: pathwise time measurability of `fbSrvLeftCount`, `fbBufLeftCount`,
  and `fbPromCount`.
- `measurable_fbOutputs_at` & `measurable_fbProm_cdf_sum_at`: fixed-`t` measurability on `Ω` of all
  simulator outputs, `fbPromDepCount`, and the promotion CDF sum `Y_t^{n,D}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section MeasurabilityInfrastructure

private def activeEnc (p : ℝ × ActiveKind) : ℝ × ℕ :=
  (p.1, match p.2 with | .init => 0 | .direct => 1 | .promoted => 2)

private def activeDec (p : ℝ × ℕ) : ℝ × ActiveKind :=
  (p.1, match p.2 with | 0 => .init | 1 => .direct | _ => .promoted)

private lemma activeDec_activeEnc (p : ℝ × ActiveKind) : activeDec (activeEnc p) = p := by
  rcases p with ⟨t, k⟩; cases k <;> rfl

private lemma measurable_activeEnc_activeDec : Measurable (activeEnc ∘ activeDec) :=
  measurable_fst.prodMk
    ((Measurable.of_discrete (f := fun n : ℕ ↦
      match (activeDec (0, n)).2 with | .init => 0 | .direct => 1 | .promoted => 2)).comp
      measurable_snd)

private def custEnc : BufCust → ℕ
  | .init r => 2 * r
  | .arr i => 2 * i + 1

private def custDec (n : ℕ) : BufCust :=
  if n % 2 = 0 then .init (n / 2) else .arr (n / 2)

private lemma custDec_custEnc (c : BufCust) : custDec (custEnc c) = c := by
  cases c with
  | init r => simp [custEnc, custDec]
  | arr i => simp [custEnc, custDec]; omega

private def depEnc (e : FBDepRec) : (ℝ × ℝ) × ℕ :=
  ((e.time, e.promSvc),
    Nat.pair (match e.kind with | .init => 0 | .direct => 1 | .promoted => 2)
      (Nat.pair (if e.prom then 1 else 0)
        (match e.promCust with | none => 0 | some c => custEnc c + 1)))

private def depPromNat (n : ℕ) : Bool :=
  (n.unpair.2.unpair.1 == 1)

private def depPromFromEnc (x : (ℝ × ℝ) × ℕ) : Bool :=
  depPromNat x.2

private lemma depPromFromEnc_depEnc (e : FBDepRec) : depPromFromEnc (depEnc e) = e.prom := by
  cases hp : e.prom <;> simp [depEnc, depPromFromEnc, depPromNat, hp]

private def ListMeas {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    (e : α → β) (l : Ω → List α) : Prop :=
  Measurable (fun ω ↦ (l ω).length) ∧
    ∀ i : ℕ, Measurable fun ω ↦ ((l ω)[i]?.map e).getD default

private lemma measurable_of_partition_nat {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {h : Ω → ℕ} (hh : Measurable h) (φ : Ω → β) (ψ : ℕ → Ω → β)
    (hψ : ∀ n, Measurable (ψ n)) (heq : ∀ n ω, h ω = n → φ ω = ψ n ω) :
    Measurable φ := by
  intro s hs
  have hpre : φ ⁻¹' s = ⋃ n : ℕ, {ω | h ω = n} ∩ (ψ n ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hφ ↦ ⟨h ω, rfl, heq (h ω) ω rfl ▸ hφ⟩,
      fun ⟨n, hn, hψn⟩ ↦ (heq n ω hn).symm ▸ hψn⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hh (measurableSet_singleton n)).inter (hψ n hs)

private lemma listMeas_of_partition_nat {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Inhabited β] {e : α → β} {h : Ω → ℕ} (hh : Measurable h) (l : Ω → List α)
    (g : ℕ → Ω → List α) (hg : ∀ n, ListMeas e (g n)) (heq : ∀ n ω, h ω = n → l ω = g n ω) :
    ListMeas e l :=
  ⟨measurable_of_partition_nat hh _ (fun n ω ↦ (g n ω).length) (fun n ↦ (hg n).1)
      fun n ω hn ↦ by rw [heq n ω hn],
    fun i ↦ measurable_of_partition_nat hh _ (fun n ω ↦ ((g n ω)[i]?.map e).getD default)
      (fun n ↦ (hg n).2 i) fun n ω hn ↦ by rw [heq n ω hn]⟩

private lemma listMeas_nil {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    (e : α → β) : ListMeas e (fun _ : Ω ↦ ([] : List α)) :=
  ⟨measurable_const, fun _ ↦ measurable_const⟩

private lemma listMeas_cons {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    {e : α → β} {x : Ω → α} {xs : Ω → List α} (hx : Measurable fun ω ↦ e (x ω))
    (hxs : ListMeas e xs) : ListMeas e (fun ω ↦ x ω :: xs ω) := by
  refine ⟨hxs.1.add_const 1, fun i ↦ ?_⟩
  cases i with
  | zero => simpa using hx
  | succ i => simpa using hxs.2 i

private lemma listMeas_tail {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    {e : α → β} {l tl : Ω → List α} (hl : ListMeas e l)
    (htl : ∀ ω, tl ω = match l ω with | [] => [] | _ :: cs => cs) :
    ListMeas e tl := by
  refine ⟨?_, fun i ↦ ?_⟩
  · have heq : (fun ω ↦ (tl ω).length) = fun ω ↦ (l ω).length - 1 := by
      ext ω; rw [htl ω]; cases l ω <;> simp
    rw [heq]; exact hl.1.sub_const 1
  · have heq : (fun ω ↦ ((tl ω)[i]?.map e).getD default) =
        fun ω ↦ ((l ω)[i + 1]?.map e).getD default := by
      ext ω; rw [htl ω]; cases l ω <;> simp
    rw [heq]; exact hl.2 (i + 1)

private lemma listMeas_snoc {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    {e : α → β} {xs : Ω → List α} {x : Ω → α} (hxs : ListMeas e xs)
    (hx : Measurable fun ω ↦ e (x ω)) : ListMeas e (fun ω ↦ xs ω ++ [x ω]) := by
  refine ⟨by simpa using hxs.1.add_const 1, fun i ↦ ?_⟩
  have heq : (fun ω ↦ (((xs ω ++ [x ω])[i]?.map e).getD default)) = fun ω ↦
      if i < (xs ω).length then ((xs ω)[i]?.map e).getD default
      else if i = (xs ω).length then e (x ω) else default := by
    ext ω
    by_cases h1 : i < (xs ω).length
    · rw [List.getElem?_append_left h1]; simp [h1]
    · have hge : (xs ω).length ≤ i := not_lt.mp h1
      rw [List.getElem?_append_right hge]
      by_cases h2 : i = (xs ω).length
      · subst h2; simp
      · have hgt : 0 < i - (xs ω).length := by omega
        have hn : ([x ω] : List α)[i - (xs ω).length]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [h1, h2, hn]
  rw [heq]
  exact (hxs.2 i).ite (measurableSet_lt measurable_const hxs.1)
    (hx.ite (measurableSet_eq_fun measurable_const hxs.1) measurable_const)

private lemma listMeas_ite {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    {e : α → β} {S : Set Ω} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {l₁ l₂ : Ω → List α} (h1 : ListMeas e l₁) (h2 : ListMeas e l₂) :
    ListMeas e (fun ω ↦ if ω ∈ S then l₁ ω else l₂ ω) := by
  have hlen : (fun ω ↦ (if ω ∈ S then l₁ ω else l₂ ω).length) =
      fun ω ↦ if ω ∈ S then (l₁ ω).length else (l₂ ω).length := by ext ω; split_ifs <;> rfl
  refine ⟨hlen ▸ h1.1.ite hS h2.1, fun i ↦ ?_⟩
  have heq : (fun ω ↦ (((if ω ∈ S then l₁ ω else l₂ ω)[i]?.map e).getD default)) =
      fun ω ↦ if ω ∈ S then ((l₁ ω)[i]?.map e).getD default
        else ((l₂ ω)[i]?.map e).getD default := by
    ext ω; split_ifs <;> rfl
  rw [heq]; exact (h1.2 i).ite hS (h2.2 i)

private lemma listMeas_map_sum {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Inhabited β] {e : α → β} {l : Ω → List α} (hl : ListMeas e l)
    {φ : β → ℝ} (hφ : Measurable φ) :
    Measurable fun ω ↦ ((l ω).map (fun x ↦ φ (e x))).sum := by
  let ψ (n : ℕ) (ω : Ω) : ℝ :=
    ∑ i ∈ Finset.range n, φ (((l ω)[i]?.map e).getD default)
  refine measurable_of_partition_nat hl.1 _ ψ (fun n ↦ ?_) fun n ω hn ↦ ?_
  · exact Finset.measurable_sum _ fun i _ ↦ hφ.comp (hl.2 i)
  · dsimp only [ψ]
    clear ψ
    have heq : ∀ xs : List α, (xs.map (fun x ↦ φ (e x))).sum =
        ∑ i ∈ Finset.range xs.length, φ ((xs[i]?.map e).getD default) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
        simp [add_comm]
    rw [heq (l ω), hn]

private lemma listMeas_countP_dep {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Inhabited β] {e : α → β} {l : Ω → List α} (hl : ListMeas e l)
    {p : Ω → β → Prop} [∀ ω b, Decidable (p ω b)]
    (hp : MeasurableSet {q : Ω × β | p q.1 q.2}) :
    Measurable fun ω ↦ (l ω).countP (fun x ↦ decide (p ω (e x))) := by
  let ψ (n : ℕ) (ω : Ω) : ℕ :=
    ∑ i ∈ Finset.range n, if p ω (((l ω)[i]?.map e).getD default) then 1 else 0
  refine measurable_of_partition_nat hl.1 _ ψ (fun n ↦ ?_) fun n ω hn ↦ ?_
  · exact Finset.measurable_sum _ fun i _ ↦
      Measurable.ite ((measurable_id.prodMk (hl.2 i)) hp) measurable_const measurable_const
  · dsimp only [ψ]
    clear ψ
    have heq : ∀ xs : List α, xs.countP (fun x ↦ decide (p ω (e x))) =
        ∑ i ∈ Finset.range xs.length, if p ω ((xs[i]?.map e).getD default) then 1 else 0 := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.countP_cons, List.length_cons, Finset.sum_range_succ', ih]
        by_cases hpx : p ω (e x) <;> simp [hpx]
    rw [heq (l ω), hn]

private lemma measurable_extractMin_ofFn {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (m : ℕ) (g : Fin (m + 1) → Ω → ℝ × ActiveKind),
      (∀ i, Measurable fun ω ↦ activeEnc (g i ω)) →
      ∃ (minE : Ω → ℝ × ActiveKind) (rest : Ω → List (ℝ × ActiveKind)),
        (∀ ω, extractMinEntry (List.ofFn fun i ↦ g i ω) = some (minE ω, rest ω)) ∧
        Measurable (fun ω ↦ activeEnc (minE ω)) ∧
        (∀ ω, (rest ω).length = m) ∧
        ListMeas activeEnc rest
  | 0, g, hg => by
    refine ⟨fun ω ↦ g 0 ω, fun _ ↦ [], fun ω ↦ ?_, hg 0, fun _ ↦ rfl, listMeas_nil activeEnc⟩
    simp
  | m + 1, g, hg => by
    let g' : Fin (m + 1) → Ω → ℝ × ActiveKind := fun i ↦ g i.succ
    obtain ⟨minE', rest', hex', hmin', hlen', hrest'⟩ :=
      measurable_extractMin_ofFn m g' fun i ↦ hg i.succ
    let S : Set Ω := {ω | (g 0 ω).1 ≤ (minE' ω).1}
    have hS : MeasurableSet S := measurableSet_le
      ((measurable_fst : Measurable (Prod.fst : ℝ × ℕ → ℝ)).comp (hg 0))
      ((measurable_fst : Measurable (Prod.fst : ℝ × ℕ → ℝ)).comp hmin')
    let minE : Ω → ℝ × ActiveKind := fun ω ↦ if ω ∈ S then g 0 ω else minE' ω
    let rest : Ω → List (ℝ × ActiveKind) := fun ω ↦
      if ω ∈ S then minE' ω :: rest' ω else g 0 ω :: rest' ω
    refine ⟨minE, rest, fun ω ↦ ?_, ?_, fun ω ↦ ?_, ?_⟩
    · rw [List.ofFn_succ]
      change extractMinEntry (g 0 ω :: List.ofFn fun i : Fin (m + 1) ↦ g' i ω) = _
      have hne : ∃ a as, (List.ofFn fun i : Fin (m + 1) ↦ g' i ω) = a :: as := by
        cases hl : List.ofFn (fun i : Fin (m + 1) ↦ g' i ω) with
        | nil => have := congrArg List.length hl; simp at this
        | cons a as => exact ⟨a, as, rfl⟩
      rcases hne with ⟨a, as, has⟩
      rw [has]
      rw [extractMinEntry_cons_cons]
      have hex_ω := hex' ω
      rw [has] at hex_ω
      rw [hex_ω]
      dsimp only [minE, rest]
      by_cases hω : ω ∈ S
      · have hω' : (g 0 ω).1 ≤ (minE' ω).1 := hω
        simp only [hω, hω', ↓reduceIte]
      · have hω' : ¬(g 0 ω).1 ≤ (minE' ω).1 := hω
        simp only [hω, hω', ↓reduceIte]
    · have heq : (fun ω ↦ activeEnc (minE ω)) =
          fun ω ↦ if ω ∈ S then activeEnc (g 0 ω) else activeEnc (minE' ω) := by
        funext ω; by_cases hω : ω ∈ S <;> simp only [minE, hω, ↓reduceIte]
      rw [heq]; exact (hg 0).ite hS hmin'
    · dsimp only [rest]; split_ifs <;> simp [hlen' ω]
    · exact listMeas_ite hS (listMeas_cons hmin' hrest') (listMeas_cons (hg 0) hrest')

private structure FBStateMeas {Ω : Type*} [MeasurableSpace Ω] (f : Ω → FBState) : Prop where
  active : ListMeas activeEnc (fun ω ↦ (f ω).active)
  waiting : ListMeas custEnc (fun ω ↦ (f ω).waiting)
  nextArr : Measurable (fun ω ↦ (f ω).nextArr)
  initDep : Measurable (fun ω ↦ (f ω).initDep)
  directDep : Measurable (fun ω ↦ (f ω).directDep)
  promDep : Measurable (fun ω ↦ (f ω).promDep)
  directAdm : ListMeas id (fun ω ↦ (f ω).directAdm)
  bufAdm : ListMeas id (fun ω ↦ (f ω).bufAdm)
  blocked : ListMeas id (fun ω ↦ (f ω).blocked)
  depLog : ListMeas depEnc (fun ω ↦ (f ω).depLog)

private lemma fbStateMeas_ite {Ω : Type*} [MeasurableSpace Ω] {S : Set Ω} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) {f₁ f₂ : Ω → FBState} (h1 : FBStateMeas f₁) (h2 : FBStateMeas f₂) :
    FBStateMeas (fun ω ↦ if ω ∈ S then f₁ ω else f₂ ω) := by
  have h_na : (fun ω ↦ (if ω ∈ S then f₁ ω else f₂ ω).nextArr) =
      fun ω ↦ if ω ∈ S then (f₁ ω).nextArr else (f₂ ω).nextArr := by ext ω; split_ifs <;> rfl
  have h_id : (fun ω ↦ (if ω ∈ S then f₁ ω else f₂ ω).initDep) =
      fun ω ↦ if ω ∈ S then (f₁ ω).initDep else (f₂ ω).initDep := by ext ω; split_ifs <;> rfl
  have h_dd : (fun ω ↦ (if ω ∈ S then f₁ ω else f₂ ω).directDep) =
      fun ω ↦ if ω ∈ S then (f₁ ω).directDep else (f₂ ω).directDep := by ext ω; split_ifs <;> rfl
  have h_pd : (fun ω ↦ (if ω ∈ S then f₁ ω else f₂ ω).promDep) =
      fun ω ↦ if ω ∈ S then (f₁ ω).promDep else (f₂ ω).promDep := by ext ω; split_ifs <;> rfl
  refine ⟨?_, ?_, h_na ▸ h1.nextArr.ite hS h2.nextArr, h_id ▸ h1.initDep.ite hS h2.initDep,
    h_dd ▸ h1.directDep.ite hS h2.directDep, h_pd ▸ h1.promDep.ite hS h2.promDep, ?_, ?_, ?_, ?_⟩
  · simpa only [apply_ite FBState.active] using listMeas_ite hS h1.active h2.active
  · simpa only [apply_ite FBState.waiting] using listMeas_ite hS h1.waiting h2.waiting
  · simpa only [apply_ite FBState.directAdm] using listMeas_ite hS h1.directAdm h2.directAdm
  · simpa only [apply_ite FBState.bufAdm] using listMeas_ite hS h1.bufAdm h2.bufAdm
  · simpa only [apply_ite FBState.blocked] using listMeas_ite hS h1.blocked h2.blocked
  · simpa only [apply_ite FBState.depLog] using listMeas_ite hS h1.depLog h2.depLog

private lemma fbStateMeas_of_partition_nat {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℕ}
    (hh : Measurable h) (f : Ω → FBState) (g : ℕ → Ω → FBState) (hg : ∀ n, FBStateMeas (g n))
    (heq : ∀ n ω, h ω = n → f ω = g n ω) : FBStateMeas f :=
  ⟨listMeas_of_partition_nat hh _ (fun n ω ↦ (g n ω).active) (fun n ↦ (hg n).active)
      fun n ω hn ↦ by rw [heq n ω hn],
    listMeas_of_partition_nat hh _ (fun n ω ↦ (g n ω).waiting) (fun n ↦ (hg n).waiting)
      fun n ω hn ↦ by rw [heq n ω hn],
    measurable_of_partition_nat hh _ (fun n ω ↦ (g n ω).nextArr) (fun n ↦ (hg n).nextArr)
      fun n ω hn ↦ by rw [heq n ω hn],
    measurable_of_partition_nat hh _ (fun n ω ↦ (g n ω).initDep) (fun n ↦ (hg n).initDep)
      fun n ω hn ↦ by rw [heq n ω hn],
    measurable_of_partition_nat hh _ (fun n ω ↦ (g n ω).directDep) (fun n ↦ (hg n).directDep)
      fun n ω hn ↦ by rw [heq n ω hn],
    measurable_of_partition_nat hh _ (fun n ω ↦ (g n ω).promDep) (fun n ↦ (hg n).promDep)
      fun n ω hn ↦ by rw [heq n ω hn],
    listMeas_of_partition_nat hh _ (fun n ω ↦ (g n ω).directAdm) (fun n ↦ (hg n).directAdm)
      fun n ω hn ↦ by rw [heq n ω hn],
    listMeas_of_partition_nat hh _ (fun n ω ↦ (g n ω).bufAdm) (fun n ↦ (hg n).bufAdm)
      fun n ω hn ↦ by rw [heq n ω hn],
    listMeas_of_partition_nat hh _ (fun n ω ↦ (g n ω).blocked) (fun n ↦ (hg n).blocked)
      fun n ω hn ↦ by rw [heq n ω hn],
    listMeas_of_partition_nat hh _ (fun n ω ↦ (g n ω).depLog) (fun n ↦ (hg n).depLog)
      fun n ω hn ↦ by rw [heq n ω hn]⟩

private lemma fbStateMeas_init {Ω : Type*} [MeasurableSpace Ω] (cap : ℕ)
    {N0 : Ω → ℕ} (hN0 : Measurable N0) {V0srv : ℕ → Ω → ℝ} (hV0srv : ∀ k, Measurable (V0srv k)) :
    FBStateMeas (fun ω ↦ fbInitState cap (N0 ω) (fun k ↦ V0srv k ω)) := by
  refine ⟨⟨?_, fun i ↦ ?_⟩, ⟨?_, fun i ↦ ?_⟩, measurable_const, measurable_const, measurable_const,
    measurable_const, listMeas_nil id, listMeas_nil id, listMeas_nil id, listMeas_nil depEnc⟩
  · simpa [fbInitState_def] using hN0.min measurable_const
  · have heq : (fun ω ↦ (((fbInitState cap (N0 ω) (fun k ↦ V0srv k ω)).active[i]?.map
        activeEnc).getD default)) =
        fun ω ↦ if i < min (N0 ω) cap then (V0srv i ω, 0) else default := by
      funext ω
      by_cases hi : i < min (N0 ω) cap
      · rw [List.getElem?_eq_getElem (by simp [fbInitState_def, hi])]
        simp only [fbInitState_def, List.getElem_map, List.getElem_range, Option.map_some,
          Option.getD_some, activeEnc, hi, ↓reduceIte]
      · rw [List.getElem?_eq_none (by simp [fbInitState_def]; omega)]
        simp only [Option.map_none, Option.getD_none, hi, ↓reduceIte]
    rw [heq]
    exact ((hV0srv i).prodMk measurable_const).ite
      (measurableSet_lt measurable_const (hN0.min measurable_const)) measurable_const
  · simpa [fbInitState_def] using hN0.sub_const cap
  · have heq : (fun ω ↦ (((fbInitState cap (N0 ω) (fun k ↦ V0srv k ω)).waiting[i]?.map
        custEnc).getD default)) =
        fun ω ↦ if i < N0 ω - cap then custEnc (.init i) else default := by
      ext ω
      by_cases hi : i < N0 ω - cap
      · rw [List.getElem?_eq_getElem (by simp [fbInitState_def, hi])]
        simp [fbInitState_def, hi]
      · rw [List.getElem?_eq_none (by simp [fbInitState_def]; omega)]
        simp [hi]
    rw [heq]
    exact measurable_const.ite (measurableSet_lt measurable_const (hN0.sub_const cap))
      measurable_const

private lemma fbStateMeas_doDeparture {Ω : Type*} [MeasurableSpace Ω]
    {V0buf V : ℕ → Ω → ℝ} (hV0buf : ∀ r, Measurable (V0buf r)) (hV : ∀ i, Measurable (V i))
    {f : Ω → FBState} (hf : FBStateMeas f)
    {d : Ω → ℝ} (hd : Measurable d)
    {kind : Ω → ActiveKind} (hk : Measurable fun ω ↦ match kind ω with
      | .init => (0 : ℕ) | .direct => 1 | .promoted => 2)
    {rest : Ω → List (ℝ × ActiveKind)} (hrest : ListMeas activeEnc rest) :
    FBStateMeas (fun ω ↦
      fbDoDeparture (fun r ↦ V0buf r ω) (fun i ↦ V i ω) (f ω) (d ω) (kind ω) (rest ω)) := by
  have hk_eq (t : ActiveKind) :
      MeasurableSet {ω | kind ω = t} := by
    have : {ω | kind ω = t} = (fun ω ↦ match kind ω with
        | .init => (0 : ℕ) | .direct => 1 | .promoted => 2) ⁻¹'
        {match t with | .init => 0 | .direct => 1 | .promoted => 2} := by
      ext ω
      change (kind ω = t) ↔ _
      cases hkω : kind ω <;> cases t <;> simp [hkω]
    rw [this]; exact hk (measurableSet_singleton _)
  have hinit' : Measurable fun ω ↦ (f ω).initDep + if kind ω = .init then 1 else 0 :=
    hf.initDep.add (Measurable.ite (hk_eq .init) measurable_const measurable_const)
  have hdir' : Measurable fun ω ↦ (f ω).directDep + if kind ω = .direct then 1 else 0 :=
    hf.directDep.add (Measurable.ite (hk_eq .direct) measurable_const measurable_const)
  have hprom' : Measurable fun ω ↦ (f ω).promDep + if kind ω = .promoted then 1 else 0 :=
    hf.promDep.add (Measurable.ite (hk_eq .promoted) measurable_const measurable_const)
  let c0_code : Ω → ℕ := fun ω ↦ ((f ω).waiting[0]?.map custEnc).getD default
  have hc0_code : Measurable c0_code := hf.waiting.2 0
  have hsvc : Measurable fun ω ↦
      custSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) (custDec (c0_code ω)) :=
    measurable_of_partition_nat hc0_code _
      (fun n ω ↦ custSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) (custDec n))
      (fun n ↦ by
        cases custDec n with
        | init r => exact hV0buf r
        | arr i => exact hV i)
      fun n ω hn ↦ by rw [hn]
  let recTrue : Ω → FBDepRec := fun ω ↦
    ⟨d ω, kind ω, true, some (custDec (c0_code ω)),
      custSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) (custDec (c0_code ω))⟩
  let recFalse : Ω → FBDepRec := fun ω ↦ ⟨d ω, kind ω, false, none, 0⟩
  have hrecT : Measurable fun ω ↦ depEnc (recTrue ω) :=
    (hd.prodMk hsvc).prodMk
      ((Measurable.of_discrete
        (f := fun p : ℕ × ℕ ↦ Nat.pair p.1 (Nat.pair 1 (custEnc (custDec p.2) + 1)))).comp
        (hk.prodMk hc0_code))
  have hrecF : Measurable fun ω ↦ depEnc (recFalse ω) :=
    (hd.prodMk measurable_const).prodMk
      ((Measurable.of_discrete (f := fun k : ℕ ↦ Nat.pair k (Nat.pair 0 0))).comp hk)
  let S_nil : Set Ω := {ω | (f ω).waiting.length = 0}
  have hS_nil : MeasurableSet S_nil := measurableSet_eq_fun hf.waiting.1 measurable_const
  let waitTail : Ω → List BufCust := fun ω ↦ match (f ω).waiting with | [] => [] | _ :: cs => cs
  let gNil : Ω → FBState := fun ω ↦
    { f ω with
      active := rest ω
      initDep := (f ω).initDep + if kind ω = .init then 1 else 0
      directDep := (f ω).directDep + if kind ω = .direct then 1 else 0
      promDep := (f ω).promDep + if kind ω = .promoted then 1 else 0
      depLog := recFalse ω :: (f ω).depLog }
  let gCons : Ω → FBState := fun ω ↦
    { f ω with
      active := (d ω + custSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω)
        (custDec (c0_code ω)), .promoted) :: rest ω
      waiting := waitTail ω
      initDep := (f ω).initDep + if kind ω = .init then 1 else 0
      directDep := (f ω).directDep + if kind ω = .direct then 1 else 0
      promDep := (f ω).promDep + if kind ω = .promoted then 1 else 0
      depLog := recTrue ω :: (f ω).depLog }
  have hgNil : FBStateMeas gNil :=
    ⟨hrest, hf.waiting, hf.nextArr, hinit', hdir', hprom', hf.directAdm, hf.bufAdm, hf.blocked,
      listMeas_cons hrecF hf.depLog⟩
  have hgCons : FBStateMeas gCons :=
    ⟨listMeas_cons ((hd.add hsvc).prodMk measurable_const) hrest,
      listMeas_tail hf.waiting
        (fun ω ↦ by dsimp only [gCons, waitTail]; cases (f ω).waiting <;> rfl),
      hf.nextArr, hinit', hdir', hprom', hf.directAdm, hf.bufAdm, hf.blocked,
      listMeas_cons hrecT hf.depLog⟩
  have heq : (fun ω ↦
      fbDoDeparture (fun r ↦ V0buf r ω) (fun i ↦ V i ω) (f ω) (d ω) (kind ω) (rest ω)) =
      fun ω ↦ if ω ∈ S_nil then gNil ω else gCons ω := by
    ext ω
    by_cases h0 : (f ω).waiting.length = 0
    · have hw : (f ω).waiting = [] := List.length_eq_zero_iff.mp h0
      simp [fbDoDeparture_def, hw, S_nil, gNil, recFalse]
    · obtain ⟨c, cs, hw⟩ := List.exists_cons_of_ne_nil (mt List.length_eq_zero_iff.mpr h0)
      have hc_eq : custDec (c0_code ω) = c := by
        simp [c0_code, hw, custDec_custEnc]
      simp [fbDoDeparture_def, hw, S_nil, gCons, waitTail, recTrue, hc_eq]
  rw [heq]
  exact fbStateMeas_ite hS_nil hgNil hgCons

private lemma fbStateMeas_doArrival {Ω : Type*} [MeasurableSpace Ω] (cap buf : ℕ)
    {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i)) {f : Ω → FBState} (hf : FBStateMeas f)
    {ta : Ω → ℝ} (hta : Measurable ta) :
    FBStateMeas (fun ω ↦ fbDoArrival cap buf (fun i ↦ V i ω) (f ω) (ta ω)) := by
  have hVi : Measurable fun ω ↦ V (f ω).nextArr ω :=
    measurable_of_partition_nat hf.nextArr _ (fun i ω ↦ V i ω) hV fun i ω hi ↦ by rw [hi]
  have hS1 : MeasurableSet {ω | (f ω).active.length < cap} :=
    measurableSet_lt hf.active.1 measurable_const
  have hS2 : MeasurableSet {ω | (f ω).waiting.length < buf} :=
    measurableSet_lt hf.waiting.1 measurable_const
  let g1 : Ω → FBState := fun ω ↦
    { f ω with
      active := (ta ω + V (f ω).nextArr ω, .direct) :: (f ω).active
      nextArr := (f ω).nextArr + 1
      directAdm := ((f ω).nextArr, ta ω) :: (f ω).directAdm }
  let g2 : Ω → FBState := fun ω ↦
    { f ω with
      waiting := (f ω).waiting ++ [.arr (f ω).nextArr]
      nextArr := (f ω).nextArr + 1
      bufAdm := ((f ω).nextArr, ta ω) :: (f ω).bufAdm }
  let g3 : Ω → FBState := fun ω ↦
    { f ω with
      nextArr := (f ω).nextArr + 1
      blocked := ((f ω).nextArr, ta ω) :: (f ω).blocked }
  have hg1 : FBStateMeas g1 :=
    ⟨listMeas_cons ((hta.add hVi).prodMk measurable_const) hf.active, hf.waiting,
      hf.nextArr.add_const 1, hf.initDep, hf.directDep, hf.promDep,
      listMeas_cons (hf.nextArr.prodMk hta) hf.directAdm, hf.bufAdm, hf.blocked, hf.depLog⟩
  have hg2 : FBStateMeas g2 :=
    ⟨hf.active,
      listMeas_snoc hf.waiting
        ((Measurable.of_discrete (f := fun n : ℕ ↦ custEnc (.arr n))).comp hf.nextArr),
      hf.nextArr.add_const 1, hf.initDep, hf.directDep, hf.promDep, hf.directAdm,
      listMeas_cons (hf.nextArr.prodMk hta) hf.bufAdm, hf.blocked, hf.depLog⟩
  have hg3 : FBStateMeas g3 :=
    ⟨hf.active, hf.waiting, hf.nextArr.add_const 1, hf.initDep, hf.directDep, hf.promDep,
      hf.directAdm, hf.bufAdm, listMeas_cons (hf.nextArr.prodMk hta) hf.blocked, hf.depLog⟩
  have heq : (fun ω ↦ fbDoArrival cap buf (fun i ↦ V i ω) (f ω) (ta ω)) = fun ω ↦
      if ω ∈ {ω | (f ω).active.length < cap} then g1 ω
      else if ω ∈ {ω | (f ω).waiting.length < buf} then g2 ω else g3 ω := by
    ext ω; rw [fbDoArrival_def]; dsimp only [g1, g2, g3]
    by_cases h1 : ω ∈ {ω | (f ω).active.length < cap}
    · have h1' : (f ω).active.length < cap := h1
      simp only [h1, h1', ↓reduceIte]
    · have h1' : ¬(f ω).active.length < cap := h1
      by_cases h2 : ω ∈ {ω | (f ω).waiting.length < buf}
      · have h2' : (f ω).waiting.length < buf := h2
        simp only [h1, h1', h2, h2', ↓reduceIte]
      · have h2' : ¬(f ω).waiting.length < buf := h2
        simp only [h1, h1', h2, h2', ↓reduceIte]
  rw [heq]
  exact fbStateMeas_ite hS1 hg1 (fbStateMeas_ite hS2 hg2 hg3)

private lemma fbCmp_measurableSet {Ω : Type*} [MeasurableSpace Ω] (strict : Bool)
    {x b : Ω → ℝ} (hx : Measurable x) (hb : Measurable b) :
    MeasurableSet {ω | fbCmp strict (x ω) (b ω) = true} := by
  cases strict
  · simpa [fbCmp_false] using measurableSet_le hx hb
  · simpa [fbCmp_true] using measurableSet_lt hx hb

private lemma fbStateMeas_stepUntil {Ω : Type*} [MeasurableSpace Ω] (cap buf : ℕ)
    {V0buf : ℕ → Ω → ℝ} (hV0buf : ∀ r, Measurable (V0buf r))
    {A : Ω → Measure ℝ} (hA : Measurable A) {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (strict : Bool) {bound : Ω → ℝ} (hbound : Measurable bound)
    {f : Ω → FBState} (hf : FBStateMeas f) :
    FBStateMeas (fun ω ↦ fbStepUntil cap buf (fun r ↦ V0buf r ω) (A ω) (fun i ↦ V i ω)
      strict (bound ω) (f ω)) := by
  have hT : Measurable fun ω ↦ countingJumpTime (A ω) (f ω).nextArr :=
    measurable_of_partition_nat hf.nextArr _ (fun i ω ↦ countingJumpTime (A ω) i)
      (fun i ↦ (measurable_countingJumpTime i).comp hA) fun i ω hi ↦ by rw [hi]
  have hTr : Measurable fun ω ↦ (countingJumpTime (A ω) (f ω).nextArr).toReal :=
    ENNReal.measurable_toReal.comp hT
  have hS_top : MeasurableSet {ω | countingJumpTime (A ω) (f ω).nextArr = ∞} :=
    measurableSet_eq_fun hT measurable_const
  have hS_ta : MeasurableSet {ω | fbCmp strict (countingJumpTime (A ω) (f ω).nextArr).toReal
      (bound ω) = true} :=
    fbCmp_measurableSet strict hTr hbound
  have hArr := fbStateMeas_doArrival cap buf hV hf hTr
  refine fbStateMeas_of_partition_nat hf.active.1 _ (fun n ω ↦ match n with
    | 0 => if countingJumpTime (A ω) (f ω).nextArr = ∞ then f ω
        else if fbCmp strict (countingJumpTime (A ω) (f ω).nextArr).toReal (bound ω) then
          fbDoArrival cap buf (fun i ↦ V i ω) (f ω)
            (countingJumpTime (A ω) (f ω).nextArr).toReal
        else f ω
    | m + 1 =>
        let g : Fin (m + 1) → Ω → ℝ × ActiveKind := fun i ω ↦
          activeDec (((f ω).active[i.1]?.map activeEnc).getD default)
        let hg : ∀ i, Measurable fun ω ↦ activeEnc (g i ω) := fun i ↦
          measurable_activeEnc_activeDec.comp (hf.active.2 i.1)
        let minE := (measurable_extractMin_ofFn m g hg).choose
        let rest := (measurable_extractMin_ofFn m g hg).choose_spec.choose
        if countingJumpTime (A ω) (f ω).nextArr = ∞ then
          if fbCmp strict (minE ω).1 (bound ω) then
            fbDoDeparture (fun r ↦ V0buf r ω) (fun i ↦ V i ω) (f ω)
              (minE ω).1 (minE ω).2 (rest ω)
          else f ω
        else if (minE ω).1 < (countingJumpTime (A ω) (f ω).nextArr).toReal then
          if fbCmp strict (minE ω).1 (bound ω) then
            fbDoDeparture (fun r ↦ V0buf r ω) (fun i ↦ V i ω) (f ω)
              (minE ω).1 (minE ω).2 (rest ω)
          else f ω
        else if fbCmp strict (countingJumpTime (A ω) (f ω).nextArr).toReal (bound ω) then
          fbDoArrival cap buf (fun i ↦ V i ω) (f ω)
            (countingJumpTime (A ω) (f ω).nextArr).toReal
        else f ω) ?_ ?_
  · intro n
    cases n with
    | zero =>
      dsimp only
      exact fbStateMeas_ite hS_top hf (fbStateMeas_ite hS_ta hArr hf)
    | succ m =>
      dsimp only
      let g : Fin (m + 1) → Ω → ℝ × ActiveKind := fun i ω ↦
        activeDec (((f ω).active[i.1]?.map activeEnc).getD default)
      have hg : ∀ i, Measurable fun ω ↦ activeEnc (g i ω) := fun i ↦
        measurable_activeEnc_activeDec.comp (hf.active.2 i.1)
      have hspec := (measurable_extractMin_ofFn m g hg).choose_spec.choose_spec
      let minE := (measurable_extractMin_ofFn m g hg).choose
      let rest := (measurable_extractMin_ofFn m g hg).choose_spec.choose
      have hminE : Measurable fun ω ↦ activeEnc (minE ω) := hspec.2.1
      have hminE1 : Measurable fun ω ↦ (minE ω).1 :=
        (measurable_fst : Measurable (Prod.fst : ℝ × ℕ → ℝ)).comp hminE
      have hrest : ListMeas activeEnc rest := hspec.2.2.2
      have hDep := fbStateMeas_doDeparture hV0buf hV hf hminE1
        (measurable_snd.comp hminE) hrest
      have hS_m : MeasurableSet {ω | fbCmp strict (minE ω).1 (bound ω) = true} :=
        fbCmp_measurableSet strict hminE1 hbound
      have hS_lt : MeasurableSet {ω | (minE ω).1 < (countingJumpTime (A ω) (f ω).nextArr).toReal} :=
        measurableSet_lt hminE1 hTr
      exact fbStateMeas_ite hS_top (fbStateMeas_ite hS_m hDep hf)
        (fbStateMeas_ite hS_lt (fbStateMeas_ite hS_m hDep hf) (fbStateMeas_ite hS_ta hArr hf))
  · intro n ω hn
    cases n with
    | zero =>
      have hnil : (f ω).active = [] := List.length_eq_zero_iff.mp hn
      have hmin : extractMinEntry (f ω).active = none := (extractMinEntry_none_iff _).mpr hnil
      simp only [fbStepUntil_def, hmin]
      cases countingJumpTime (A ω) (f ω).nextArr
      · rfl
      · simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]; rfl
    | succ m =>
      let g : Fin (m + 1) → Ω → ℝ × ActiveKind := fun i ω ↦
        activeDec (((f ω).active[i.1]?.map activeEnc).getD default)
      have hg : ∀ i, Measurable fun ω ↦ activeEnc (g i ω) := fun i ↦
        measurable_activeEnc_activeDec.comp (hf.active.2 i.1)
      have hspec := (measurable_extractMin_ofFn m g hg).choose_spec.choose_spec
      have hofFn : (List.ofFn fun i : Fin (m + 1) ↦ g i ω) = (f ω).active := by
        refine List.ext_getElem (by simp [hn]) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_ofFn, g]
        rw [List.getElem?_eq_getElem hi2]
        simp [activeDec_activeEnc]
      have hmin : extractMinEntry (f ω).active = some (_, _) := hofFn ▸ hspec.1 ω
      simp only [fbStepUntil_def, hmin]
      cases countingJumpTime (A ω) (f ω).nextArr
      · rfl
      · simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]; rfl

private lemma fbStateMeas_runSteps {Ω : Type*} [MeasurableSpace Ω] (cap buf : ℕ)
    {N0 : Ω → ℕ} (hN0 : Measurable N0)
    {V0srv V0buf : ℕ → Ω → ℝ} (hV0srv : ∀ r, Measurable (V0srv r))
    (hV0buf : ∀ r, Measurable (V0buf r))
    {A : Ω → Measure ℝ} (hA : Measurable A) {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (strict : Bool) {bound : Ω → ℝ} (hbound : Measurable bound) (k : ℕ) :
    FBStateMeas (fun ω ↦ fbRunSteps cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
      (A ω) (fun i ↦ V i ω) strict (bound ω) k) := by
  induction k with
  | zero => exact fbStateMeas_init cap hN0 hV0srv
  | succ k ih => exact fbStateMeas_stepUntil cap buf hV0buf hA hV strict hbound ih

private lemma fbStateMeas_state {Ω : Type*} [MeasurableSpace Ω] (cap buf : ℕ)
    {N0 : Ω → ℕ} (hN0 : Measurable N0)
    {V0srv V0buf : ℕ → Ω → ℝ} (hV0srv : ∀ r, Measurable (V0srv r))
    (hV0buf : ∀ r, Measurable (V0buf r))
    {A : Ω → Measure ℝ} (hA : Measurable A) {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (strict : Bool) {bound : Ω → ℝ} (hbound : Measurable bound) (T : ℝ) :
    FBStateMeas (fun ω ↦ fbRunSteps cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
      (A ω) (fun i ↦ V i ω) strict (bound ω) (fbFuel (N0 ω) (A ω) T)) := by
  have hK : Measurable fun ω ↦ fbFuel (N0 ω) (A ω) T :=
    ((Nat.measurable_floor.comp ((measurable_measure_real measurableSet_Ioc).comp hA)).const_mul
      2).add hN0
  exact fbStateMeas_of_partition_nat hK _
    (fun k ω ↦ fbRunSteps cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
      (A ω) (fun i ↦ V i ω) strict (bound ω) k)
    (fun k ↦ fbStateMeas_runSteps cap buf hN0 hV0srv hV0buf hA hV strict hbound k)
    fun k ω hk ↦ by rw [hk]

end MeasurabilityInfrastructure

section MeasurabilityTheorems

/-- Fixed-`u` measurability of `fbSrvLeftCount` and `fbBufLeftCount` with respect to
`(N0, V0srv, V0buf, μ, V)`. -/
theorem measurable_fbLeftCount_data (cap buf : ℕ) (u : ℝ) :
    Measurable (fun p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        fbSrvLeftCount cap buf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 u) ∧
      Measurable (fun p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        fbBufLeftCount cap buf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 u) := by
  let D := ℕ × (ℕ → ℝ) × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ)
  have hst := fbStateMeas_state cap buf (N0 := fun p : D ↦ p.1) measurable_fst
    (V0srv := fun r (p : D) ↦ p.2.1 r)
    (fun r ↦ (measurable_pi_apply r).comp (measurable_fst.comp measurable_snd))
    (V0buf := fun r (p : D) ↦ p.2.2.1 r)
    (fun r ↦ (measurable_pi_apply r).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    (A := fun p : D ↦ p.2.2.2.1)
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (V := fun i (p : D) ↦ p.2.2.2.2 i)
    (fun i ↦ (measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    true (bound := fun _ ↦ u) measurable_const u
  exact ⟨hst.active.1, hst.waiting.1⟩

/-- Joint `(t, ω)` measurability of `fbSrvLeftCountIic ... T t` and `fbBufLeftCountIic ... T t`. -/
theorem measurable_fbLeftCountIic_prod {Ω : Type*} [MeasurableSpace Ω] (cap buf : ℕ)
    {N0 : Ω → ℕ} (hN0 : Measurable N0)
    {V0srv V0buf : ℕ → Ω → ℝ} (hV0srv : ∀ r, Measurable (V0srv r))
    (hV0buf : ∀ r, Measurable (V0buf r))
    {A : Ω → Measure ℝ} (hA : Measurable A) {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (T : ℝ) :
    Measurable (fun q : ℝ × Ω ↦
        fbSrvLeftCountIic cap buf (N0 q.2) (fun r ↦ V0srv r q.2) (fun r ↦ V0buf r q.2)
          (A q.2) (fun i ↦ V i q.2) T q.1) ∧
      Measurable (fun q : ℝ × Ω ↦
        fbBufLeftCountIic cap buf (N0 q.2) (fun r ↦ V0srv r q.2) (fun r ↦ V0buf r q.2)
          (A q.2) (fun i ↦ V i q.2) T q.1) := by
  have hst := fbStateMeas_state cap buf (N0 := fun q : ℝ × Ω ↦ N0 q.2) (hN0.comp measurable_snd)
    (V0srv := fun r q ↦ V0srv r q.2) (fun r ↦ (hV0srv r).comp measurable_snd)
    (V0buf := fun r q ↦ V0buf r q.2) (fun r ↦ (hV0buf r).comp measurable_snd)
    (A := fun q ↦ A q.2) (hA.comp measurable_snd)
    (V := fun i q ↦ V i q.2) (fun i ↦ (hV i).comp measurable_snd)
    true measurable_fst T
  exact ⟨hst.active.1, hst.waiting.1⟩

private lemma measurable_of_eq_Iic_nat {α : Type*} [MeasurableSpace α] (f : ℝ → α)
    (g : ℕ → ℝ → α) (hg : ∀ N, Measurable (g N))
    (heq : ∀ N : ℕ, ∀ u : ℝ, u ≤ N → f u = g N u) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ N : ℕ, Iic (N : ℝ) ∩ (g N ⁻¹' s) := by
    ext u
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_Iic]
    exact ⟨fun hu ↦ let ⟨N, hN⟩ := exists_nat_ge u; ⟨N, hN, heq N u hN ▸ hu⟩,
      fun ⟨N, hN, hu⟩ ↦ (heq N u hN).symm ▸ hu⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun N ↦ measurableSet_Iic.inter (hg N hs)

/-- Pathwise time measurability of `fbSrvLeftCount`, `fbBufLeftCount`, and `fbPromCount` for an
orderly locally finite measure `μ`. -/
theorem measurable_fbLeftCount_time (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) :
    Measurable (fun u ↦ fbSrvLeftCount cap buf N0 V0srv V0buf μ V u) ∧
      Measurable (fun u ↦ fbBufLeftCount cap buf N0 V0srv V0buf μ V u) ∧
      Measurable (fun u ↦ fbPromCount cap buf N0 V0srv V0buf μ V u) := by
  have hat_eq (N : ℕ) {u : ℝ} (hu : u ≤ N) :
      fbStateAt cap buf N0 V0srv V0buf μ V u =
        fbRunSteps cap buf N0 V0srv V0buf μ V false u (fbFuel N0 μ (N : ℝ)) := by
    have hmax : max u 0 ≤ (N : ℝ) := max_le hu (Nat.cast_nonneg N)
    have hle : fbFuel N0 μ (max u 0) ≤ fbFuel N0 μ (N : ℝ) := by
      simp only [fbFuel_def, max_eq_left (le_max_right u 0), max_eq_left (Nat.cast_nonneg N)]
      refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.floor_mono ?_)) N0
      exact measureReal_mono (Ioc_subset_Ioc_right hmax) (hfin N (Nat.cast_nonneg N)).ne
    have hfuel_eq : fbFuel N0 μ (max u 0) = fbFuel N0 μ u := by
      simp only [fbFuel_def, max_eq_left (le_max_right u 0)]
    have hstab := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
      (strict := false) (bound := u) (T := max u 0) (le_max_right u 0)
      (fun x hx ↦ by
        simp only [fbCmp_false, decide_eq_true_eq] at hx
        exact hx.trans (le_max_left u 0))
      (fbFuel N0 μ (N : ℝ)) hle).2
    simpa only [fbStateAt_def, hfuel_eq] using hstab.symm
  have h_time_lt (N : ℕ) : FBStateMeas (fun u : ℝ ↦ fbStateLtIic cap buf N0 V0srv V0buf μ V N u) :=
    fbStateMeas_runSteps cap buf measurable_const (fun _ ↦ measurable_const)
      (fun _ ↦ measurable_const) measurable_const (fun _ ↦ measurable_const)
      true measurable_id (fbFuel N0 μ N)
  have h_time_at (N : ℕ) : FBStateMeas (fun u : ℝ ↦
      fbRunSteps cap buf N0 V0srv V0buf μ V false u (fbFuel N0 μ N)) :=
    fbStateMeas_runSteps cap buf measurable_const (fun _ ↦ measurable_const)
      (fun _ ↦ measurable_const) measurable_const (fun _ ↦ measurable_const)
      false measurable_id (fbFuel N0 μ N)
  refine ⟨?_, ?_, ?_⟩
  · exact measurable_of_eq_Iic_nat _ (fun N u ↦ fbSrvLeftCountIic cap buf N0 V0srv V0buf μ V N u)
      (fun N ↦ (h_time_lt N).active.1) fun N u hN ↦
      (fbSrvLeftCountIic_eq cap buf N0 V0srv V0buf hint hfin V (Nat.cast_nonneg N) hN).symm
  · exact measurable_of_eq_Iic_nat _ (fun N u ↦ fbBufLeftCountIic cap buf N0 V0srv V0buf μ V N u)
      (fun N ↦ (h_time_lt N).waiting.1) fun N u hN ↦
      (fbBufLeftCountIic_eq cap buf N0 V0srv V0buf hint hfin V (Nat.cast_nonneg N) hN).symm
  · refine measurable_of_eq_Iic_nat _
      (fun N u ↦ (fbRunSteps cap buf N0 V0srv V0buf μ V false u
        (fbFuel N0 μ N)).depLog.countP (·.prom))
      (fun N ↦ ?_) fun N u hN ↦ by simp only [fbPromCount_def, hat_eq N hN]
    have hd : Measurable depPromNat := Measurable.of_discrete
    have hm := listMeas_countP_dep (p := fun _ b ↦ depPromNat b.2 = true) (h_time_at N).depLog
      ((hd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton true))
    have heq : (fun u ↦ (fbRunSteps cap buf N0 V0srv V0buf μ V false u
        (fbFuel N0 μ N)).depLog.countP (·.prom)) =
        fun u ↦ (fbRunSteps cap buf N0 V0srv V0buf μ V false u
          (fbFuel N0 μ N)).depLog.countP (fun e ↦ decide (depPromNat (depEnc e).2 = true)) := by
      ext u; refine List.countP_congr fun e _ ↦ ?_
      have hpe : depPromNat (depEnc e).2 = e.prom := depPromFromEnc_depEnc e
      simp [hpe]
    rw [heq]; exact hm

/-- Fixed-`t` measurability on `Ω` of all finite-buffer simulator output counts. -/
theorem measurable_fbOutputs_at {Ω : Type*} [MeasurableSpace Ω] (cap buf : ℕ)
    {N0 : Ω → ℕ} (hN0 : Measurable N0)
    {V0srv V0buf : ℕ → Ω → ℝ} (hV0srv : ∀ r, Measurable (V0srv r))
    (hV0buf : ∀ r, Measurable (V0buf r))
    {A : Ω → Measure ℝ} (hA : Measurable A) {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (t : ℝ) :
    Measurable (fun ω ↦ fbSrvCount cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
        (A ω) (fun i ↦ V i ω) t) ∧
      Measurable (fun ω ↦ fbBufCount cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
        (A ω) (fun i ↦ V i ω) t) ∧
      Measurable (fun ω ↦ fbDepCount cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
        (A ω) (fun i ↦ V i ω) t) ∧
      Measurable (fun ω ↦ fbPromCount cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
        (A ω) (fun i ↦ V i ω) t) ∧
      Measurable (fun ω ↦ fbDirectAdmCount cap buf (N0 ω) (fun r ↦ V0srv r ω)
        (fun r ↦ V0buf r ω) (A ω) (fun i ↦ V i ω) t) ∧
      Measurable (fun ω ↦ fbBufAdmCount cap buf (N0 ω) (fun r ↦ V0srv r ω)
        (fun r ↦ V0buf r ω) (A ω) (fun i ↦ V i ω) t) ∧
      Measurable (fun ω ↦ fbBlockedCount cap buf (N0 ω) (fun r ↦ V0srv r ω)
        (fun r ↦ V0buf r ω) (A ω) (fun i ↦ V i ω) t) := by
  have hst := fbStateMeas_state cap buf hN0 hV0srv hV0buf hA hV false
    (measurable_const : Measurable fun _ : Ω ↦ t) t
  refine ⟨hst.active.1, hst.waiting.1, hst.depLog.1, ?_,
    hst.directAdm.1, hst.bufAdm.1, hst.blocked.1⟩
  have hd : Measurable depPromNat := Measurable.of_discrete
  have hm := listMeas_countP_dep (p := fun _ b ↦ depPromNat b.2 = true) hst.depLog
    ((hd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton true))
  have heq : (fun ω ↦ fbPromCount cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
      (A ω) (fun i ↦ V i ω) t) =
      fun ω ↦ (fbStateAt cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω) (A ω)
        (fun i ↦ V i ω) t).depLog.countP (fun e ↦ decide (depPromNat (depEnc e).2 = true)) := by
    ext ω; rw [fbPromCount_def]; refine List.countP_congr fun e _ ↦ ?_
    have hpe : depPromNat (depEnc e).2 = e.prom := depPromFromEnc_depEnc e
    simp [hpe]
  rw [heq]; exact hm

/-- Fixed-`t` measurability on `Ω` of the direct-admission departure count `D_t^{n,A}`. -/
theorem measurable_fbDirectDepCount_at {Ω : Type*} [MeasurableSpace Ω] (cap buf : ℕ)
    {N0 : Ω → ℕ} (hN0 : Measurable N0)
    {V0srv V0buf : ℕ → Ω → ℝ} (hV0srv : ∀ r, Measurable (V0srv r))
    (hV0buf : ∀ r, Measurable (V0buf r))
    {A : Ω → Measure ℝ} (hA : Measurable A) {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (t : ℝ) :
    Measurable fun ω ↦ fbDirectDepCount cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
      (A ω) (fun i ↦ V i ω) t := by
  have hst := fbStateMeas_state cap buf hN0 hV0srv hV0buf hA hV false
    (measurable_const : Measurable fun _ : Ω ↦ t) t
  have hsum_m : Measurable fun q : Ω × (ℕ × ℝ) ↦ q.2.2 + V q.2.1 q.1 :=
    measurable_of_partition_nat (measurable_fst.comp measurable_snd) _
      (fun k q ↦ q.2.2 + V k q.1)
      (fun k ↦ (measurable_snd.comp measurable_snd).add ((hV k).comp measurable_fst))
      fun k q hk ↦ by dsimp only [Function.comp_apply] at hk; rw [hk]
  exact listMeas_countP_dep (p := fun ω b ↦ b.2 + V b.1 ω ≤ t) hst.directAdm
    (measurableSet_le hsum_m measurable_const)

/-- Fixed-`(t, T)` measurability on `Ω` of `fbPromDepCount` and the promotion CDF sum
`∑_{e ∈ depLog(T), e.prom ∧ e.time ≤ t} cdf G (t - e.time)` (`Y_t^{n,D}`). -/
theorem measurable_fbProm_cdf_sum_at {Ω : Type*} [MeasurableSpace Ω] (cap buf : ℕ)
    {N0 : Ω → ℕ} (hN0 : Measurable N0)
    {V0srv V0buf : ℕ → Ω → ℝ} (hV0srv : ∀ r, Measurable (V0srv r))
    (hV0buf : ∀ r, Measurable (V0buf r))
    {A : Ω → Measure ℝ} (hA : Measurable A) {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (G : Measure ℝ) (T t : ℝ) :
    Measurable (fun ω ↦ fbPromDepCount cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
        (A ω) (fun i ↦ V i ω) t) ∧
      Measurable (fun ω ↦ (((fbStateAt cap buf (N0 ω) (fun r ↦ V0srv r ω)
          (fun r ↦ V0buf r ω) (A ω) (fun i ↦ V i ω) T).depLog.filter
          (fun e ↦ e.prom && fbCmp false e.time t)).map
          (fun e ↦ (cdf G (t - e.time) : ℝ))).sum) := by
  have hst_t := fbStateMeas_state cap buf hN0 hV0srv hV0buf hA hV false
    (measurable_const : Measurable fun _ : Ω ↦ t) t
  have hst_T := fbStateMeas_state cap buf hN0 hV0srv hV0buf hA hV false
    (measurable_const : Measurable fun _ : Ω ↦ T) T
  have hd : Measurable depPromNat := Measurable.of_discrete
  refine ⟨?_, ?_⟩
  · have hm := listMeas_countP_dep
      (p := fun _ b ↦ depPromNat b.2 = true ∧ b.1.1 + b.1.2 ≤ t) hst_t.depLog
      (((hd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton true)).inter
        (measurableSet_le ((measurable_fst.comp (measurable_fst.comp measurable_snd)).add
          (measurable_snd.comp (measurable_fst.comp measurable_snd)))
          (measurable_const : Measurable fun _ : Ω × ((ℝ × ℝ) × ℕ) ↦ t)))
    have heq : (fun ω ↦ fbPromDepCount cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
        (A ω) (fun i ↦ V i ω) t) =
        fun ω ↦ (fbStateAt cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω) (A ω)
          (fun i ↦ V i ω) t).depLog.countP (fun e ↦ decide (depPromNat (depEnc e).2 = true ∧
            (depEnc e).1.1 + (depEnc e).1.2 ≤ t)) := by
      ext ω; rw [fbPromDepCount_def, List.countP_filter]
      refine List.countP_congr fun e _ ↦ ?_
      have hpe : depPromNat (depEnc e).2 = e.prom := depPromFromEnc_depEnc e
      have ht1 : (depEnc e).1.1 = e.time := rfl
      have ht2 : (depEnc e).1.2 = e.promSvc := rfl
      by_cases hp' : e.prom <;> simp [hpe, ht1, ht2, hp']
    rw [heq]; exact hm
  · have hcdf_m : Measurable (fun x : ℝ ↦ (cdf G x : ℝ)) := (monotone_cdf G).measurable
    let φ : (ℝ × ℝ) × ℕ → ℝ := fun x ↦
      if depPromNat x.2 = true ∧ x.1.1 ≤ t then (cdf G (t - x.1.1) : ℝ) else 0
    have hcond : MeasurableSet {x : (ℝ × ℝ) × ℕ | depPromNat x.2 = true ∧ x.1.1 ≤ t} :=
      ((hd.comp measurable_snd) (measurableSet_singleton true)).inter
        (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
    have hφ : Measurable φ :=
      (hcdf_m.comp (measurable_const.sub (measurable_fst.comp measurable_fst))).ite
        hcond measurable_const
    have hsum := listMeas_map_sum hst_T.depLog hφ
    have heq_sum : (fun ω ↦ (((fbStateAt cap buf (N0 ω) (fun r ↦ V0srv r ω)
          (fun r ↦ V0buf r ω) (A ω) (fun i ↦ V i ω) T).depLog.filter
          (fun e ↦ e.prom && fbCmp false e.time t)).map
          (fun e ↦ (cdf G (t - e.time) : ℝ))).sum) =
        fun ω ↦ ((fbStateAt cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω) (A ω)
          (fun i ↦ V i ω) T).depLog.map (fun e ↦ φ (depEnc e))).sum := by
      ext ω
      induction (fbStateAt cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω) (A ω)
          (fun i ↦ V i ω) T).depLog with
      | nil => simp
      | cons e es ih =>
        have hpe : depPromNat (depEnc e).2 = e.prom := depPromFromEnc_depEnc e
        have htm : (depEnc e).1.1 = e.time := rfl
        let f_lhs : FBDepRec → ℝ := fun x ↦ (cdf G (t - x.time) : ℝ)
        let p_lhs : FBDepRec → Bool := fun x ↦ x.prom && fbCmp false x.time t
        change ((e :: es).filter p_lhs |>.map f_lhs).sum = _
        have h1 : p_lhs e = (e.prom && decide (e.time ≤ t)) := rfl
        have h2 : φ (depEnc e) = if e.prom && decide (e.time ≤ t) then f_lhs e else 0 := by
          dsimp only [φ, f_lhs]
          rw [hpe, htm]
          cases hp : e.prom <;> by_cases hle : e.time ≤ t <;>
            simp only [hle, Bool.true_and, Bool.false_and, Bool.false_eq_true, true_and,
              false_and, decide_true, decide_false, ↓reduceIte]
        rw [List.filter_cons, List.map_cons, List.sum_cons, h1, h2]
        cases (e.prom && decide (e.time ≤ t))
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
        · simp only [↓reduceIte, List.map_cons, List.sum_cons]; exact congrArg (f_lhs e + ·) ih
    rw [heq_sum]; exact hsum

end MeasurabilityTheorems

end Papers.arxiv_2511_07650
