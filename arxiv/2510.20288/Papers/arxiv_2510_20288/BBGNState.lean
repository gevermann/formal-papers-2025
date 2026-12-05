module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20288.BBGNPool
public import Papers.arxiv_2510_20288.Defs

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Recursive BBGN Online Algorithm on an HST (`arXiv:2510.20288`, Section 4)

Constructs the genuine causal randomized BBGN online metric matching algorithm `bbgnAlg` on
`HSTLeaf Δ h α hα` (`1 ≤ α`), proves its validity (bijection on every execution path),
server-permutation invariance (`serverPermInvariant_bbgnAlg`), and exact recursive expected-cost
characterization (`algCost_bbgnAlg_eq_bbgnTreeCost`).

## Main definitions

* `Papers.arxiv_2510_20288.BBGNState`: recursive tree-pool state for BBGN on an HST.
* `Papers.arxiv_2510_20288.bbgnTreeStep`: single recursive pool-step kernel.
* `Papers.arxiv_2510_20288.bbgnAlg`: causal BBGN online matching algorithm on `HSTLeaf Δ h α hα`.
* `Papers.arxiv_2510_20288.bbgnTreeCost`: recursive expected HST matching cost.

## Main results

* `Papers.arxiv_2510_20288.bbgnTreeStep_support_props`: validity & pool-tracking invariant.
* `Papers.arxiv_2510_20288.serverPermInvariant_bbgnAlg`: permutation invariance of `bbgnAlg`.
* `Papers.arxiv_2510_20288.algCost_bbgnAlg_eq_bbgnTreeCost`: equality of `algCost` and
  `bbgnTreeCost`.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open Cslib.Probability.PMF

section BBGNConstruction

/-- Recursive internal state of the BBGN algorithm on a `Δ`-ary HST of height `h` with `n`
servers: leaves hold their remaining available server set, while internal nodes hold the child
states together with their borrowed server pool `B`. -/
@[expose, reducible] def BBGNState (Δ : ℕ) : ℕ → ℕ → Type
  | 0, n => Finset (Fin n)
  | h + 1, n => (Fin Δ → BBGNState Δ h n) × Finset (Fin n)

instance instFintypeBBGNState {Δ h n : ℕ} : Fintype (BBGNState Δ h n) := by
  induction h with
  | zero => exact inferInstanceAs (Fintype (Finset (Fin n)))
  | succ h ih =>
    let _ := ih
    exact inferInstanceAs (Fintype ((Fin Δ → BBGNState Δ h n) × Finset (Fin n)))

instance instDecidableEqBBGNState {Δ h n : ℕ} : DecidableEq (BBGNState Δ h n) := by
  induction h with
  | zero => exact inferInstanceAs (DecidableEq (Finset (Fin n)))
  | succ h ih =>
    let _ := ih
    exact inferInstanceAs (DecidableEq ((Fin Δ → BBGNState Δ h n) × Finset (Fin n)))

/-- Servers currently exported upward by a BBGN tree state. -/
def BBGNState.exportedPool {Δ n : ℕ} : {h : ℕ} → BBGNState Δ h n → Finset (Fin n)
  | 0, avail => avail
  | _ + 1, (ch, B) => (Finset.univ.biUnion fun c : Fin Δ ↦ (ch c).exportedPool) \ B

/-- Disjoint union of the child exported pools at an internal node. -/
def BBGNState.childUnion {Δ h n : ℕ} (ch : Fin Δ → BBGNState Δ h n) : Finset (Fin n) :=
  Finset.univ.biUnion fun c : Fin Δ ↦ (ch c).exportedPool

lemma BBGNState.exportedPool_zero {Δ n : ℕ} (avail : Finset (Fin n)) :
    BBGNState.exportedPool (Δ := Δ) (h := 0) avail = avail := by rfl

lemma BBGNState.exportedPool_succ {Δ h n : ℕ} (ch : Fin Δ → BBGNState Δ h n)
    (B : Finset (Fin n)) :
    BBGNState.exportedPool (h := h + 1) (ch, B) = BBGNState.childUnion ch \ B := by rfl

lemma BBGNState.childUnion_eq {Δ h n : ℕ} (ch : Fin Δ → BBGNState Δ h n) :
    BBGNState.childUnion ch = Finset.univ.biUnion fun c : Fin Δ ↦ (ch c).exportedPool := by rfl

/-- Initial BBGN tree state for server coordinates `S` and active server subset `A`. -/
def BBGNState.init (Δ : ℕ) {n : ℕ} :
    {h : ℕ} → (Fin n → Fin h → Fin Δ) → Finset (Fin n) → BBGNState Δ h n
  | 0, _, A => A
  | _ + 1, S, A =>
    (fun c ↦ BBGNState.init Δ (fun j k ↦ S j k.succ) (A.filter fun j ↦ S j 0 = c), ∅)

lemma BBGNState.init_succ {Δ h n : ℕ} (S : Fin n → Fin (h + 1) → Fin Δ) (A : Finset (Fin n)) :
    BBGNState.init Δ S A =
      (fun c ↦ BBGNState.init Δ (fun j k ↦ S j k.succ) (A.filter fun j ↦ S j 0 = c), ∅) := by rfl

/-- Structural validity invariant of a `BBGNState` with respect to server coordinates `S`. -/
@[expose] def BBGNState.Valid {Δ n : ℕ} :
    {h : ℕ} → (Fin n → Fin h → Fin Δ) → BBGNState Δ h n → Prop
  | 0, _, _ => True
  | _ + 1, S, (ch, B) =>
    (∀ c : Fin Δ, (ch c).Valid (fun j k ↦ S j k.succ)) ∧
    (∀ c : Fin Δ, ∀ s ∈ (ch c).exportedPool, S s 0 = c) ∧
    B ⊆ BBGNState.childUnion ch

/-- Action of a server-index permutation `τ : Equiv.Perm (Fin n)` on `BBGNState`. -/
def BBGNState.mapEquiv {Δ n : ℕ} (τ : Equiv.Perm (Fin n)) :
    {h : ℕ} → BBGNState Δ h n → BBGNState Δ h n
  | 0, A => A.map τ.toEmbedding
  | _ + 1, (ch, B) => (fun c ↦ (ch c).mapEquiv τ, B.map τ.toEmbedding)

lemma BBGNState.exportedPool_init {Δ n : ℕ} :
    ∀ {h : ℕ} (S : Fin n → Fin h → Fin Δ) (A : Finset (Fin n)),
      (BBGNState.init Δ S A).exportedPool = A
  | 0, _, _ => rfl
  | h + 1, S, A => by
    change (Finset.univ.biUnion fun c : Fin Δ ↦
      (BBGNState.init Δ (fun j k ↦ S j k.succ)
        (A.filter fun j ↦ S j 0 = c)).exportedPool) \ ∅ = A
    simp_rw [BBGNState.exportedPool_init, Finset.sdiff_empty]
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hj, _⟩ ↦ hj, fun hj ↦ ⟨S j 0, hj, rfl⟩⟩

lemma BBGNState.valid_init {Δ n : ℕ} :
    ∀ {h : ℕ} (S : Fin n → Fin h → Fin Δ) (A : Finset (Fin n)),
      (BBGNState.init Δ S A).Valid S
  | 0, _, _ => trivial
  | h + 1, S, A => by
    refine ⟨fun c ↦ BBGNState.valid_init _ _, fun c s hs ↦ ?_, Finset.empty_subset _⟩
    rw [BBGNState.exportedPool_init] at hs
    exact (Finset.mem_filter.1 hs).2

lemma BBGNState.exportedPool_mapEquiv {Δ n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ∀ {h : ℕ} (st : BBGNState Δ h n),
      (st.mapEquiv τ).exportedPool = st.exportedPool.map τ.toEmbedding
  | 0, _ => rfl
  | h + 1, (ch, B) => by
    change (Finset.univ.biUnion fun c : Fin Δ ↦ ((ch c).mapEquiv τ).exportedPool) \
        B.map τ.toEmbedding =
      ((Finset.univ.biUnion fun c : Fin Δ ↦ (ch c).exportedPool) \ B).map τ.toEmbedding
    simp_rw [BBGNState.exportedPool_mapEquiv]
    ext j
    simp [Finset.mem_sdiff, Finset.mem_biUnion]

lemma BBGNState.init_comp_perm {Δ n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ∀ {h : ℕ} (S : Fin n → Fin h → Fin Δ) (A : Finset (Fin n)),
      (BBGNState.init Δ (S ∘ τ) A).mapEquiv τ =
        BBGNState.init Δ S (A.map τ.toEmbedding)
  | 0, _, _ => rfl
  | h + 1, S, A => by
    refine Prod.ext (funext fun c ↦ ?_) (by change Finset.map τ.toEmbedding ∅ = ∅; simp)
    change (BBGNState.init Δ ((fun j k ↦ S j k.succ) ∘ τ)
        (A.filter fun j ↦ S (τ j) 0 = c)).mapEquiv τ =
      BBGNState.init Δ (fun j k ↦ S j k.succ)
        ((A.map τ.toEmbedding).filter fun j ↦ S j 0 = c)
    rw [BBGNState.init_comp_perm τ (fun j k ↦ S j k.succ)]
    congr 1
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, ⟨hiA, hi0⟩, rfl⟩
      exact ⟨⟨i, hiA, rfl⟩, hi0⟩
    · rintro ⟨⟨i, hiA, rfl⟩, hi0⟩
      exact ⟨i, ⟨hiA, hi0⟩, rfl⟩

/-- Single recursive BBGN step on a `Δ`-ary HST of height `h`. -/
noncomputable def bbgnTreeStep {Δ n : ℕ} :
    {h : ℕ} → BBGNState Δ h n → (Fin h → Fin Δ) → PMF (BBGNState Δ h n × Option (Fin n))
  | 0, avail, _ =>
    if hne : avail.Nonempty then
      (uniformOfFinset avail hne).map fun s ↦ (avail.erase s, some s)
    else
      PMF.pure (avail, none)
  | _ + 1, (ch, B), r =>
    let c := r 0
    let P := BBGNState.childUnion ch
    (bbgnTreeStep (ch c) (fun k ↦ r k.succ)).bind fun x ↦
      let ch' := Function.update ch c x.1
      let op : PoolOp (Fin n) := match x.2 with
        | some s => .shrink s
        | none => .overflow
      (bbgnPoolStep P B op).map fun y ↦ ((ch', y.1), y.2.1)

lemma bbgnTreeStep_succ {Δ h n : ℕ} (ch : Fin Δ → BBGNState Δ h n) (B : Finset (Fin n))
    (r : Fin (h + 1) → Fin Δ) :
    bbgnTreeStep (h := h + 1) (ch, B) r =
      (bbgnTreeStep (ch (r 0)) (fun k ↦ r k.succ)).bind fun x ↦
        let ch' := Function.update ch (r 0) x.1
        let op : PoolOp (Fin n) := match x.2 with | some s => .shrink s | none => .overflow
        (bbgnPoolStep (BBGNState.childUnion ch) B op).map fun y ↦ ((ch', y.1), y.2.1) := by rfl

private lemma pmf_map_pure' {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b
  rw [PMF.map_apply, tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro x hx; simp [PMF.pure_apply, hx]

private lemma pmf_map_congr_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).2 ha)]

private lemma pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).2 ha)]

/-- Sum of `toReal` probabilities of a `PMF` over a `Fintype` equals `1`. -/
lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  have hto := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top p x), ENNReal.toReal_one] at hto
  exact hto

/-- Support invariants of `bbgnTreeStep`: preserves `Valid S`, and tracks `exportedPool`
deterministically (removing the returned server `s`, or emitting `none` iff `exportedPool = ∅`). -/
lemma bbgnTreeStep_support_props {Δ n : ℕ} :
    ∀ {h : ℕ} {S : Fin n → Fin h → Fin Δ} {st : BBGNState Δ h n},
      st.Valid S → ∀ (r : Fin h → Fin Δ) {st' : BBGNState Δ h n} {out : Option (Fin n)},
        (st', out) ∈ (bbgnTreeStep st r).support →
        st'.Valid S ∧
        match out with
        | some s => s ∈ st.exportedPool ∧ st'.exportedPool = st.exportedPool.erase s
        | none => st.exportedPool = ∅ ∧ st'.exportedPool = ∅
  | 0, _, avail, _, _, st', out, hsupp => by
    unfold bbgnTreeStep at hsupp
    by_cases hne : avail.Nonempty
    · simp only [hne, ↓reduceDIte, PMF.mem_support_map_iff] at hsupp
      rcases hsupp with ⟨s, hs, heq⟩
      rw [mem_support_uniformOfFinset_iff] at hs
      cases heq
      exact ⟨trivial, hs, rfl⟩
    · have he : avail = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      simp only [hne, ↓reduceDIte, PMF.mem_support_pure_iff] at hsupp
      cases hsupp
      exact ⟨trivial, he, he⟩
  | h + 1, S, (ch, B), hval, r, st', out, hsupp => by
    obtain ⟨hch_val, hch_coord, hBP⟩ := hval
    rw [bbgnTreeStep_succ, PMF.mem_support_bind_iff] at hsupp
    rcases hsupp with ⟨⟨stc', out_c⟩, hsupp_c, hsupp_p⟩
    rw [PMF.mem_support_map_iff] at hsupp_p
    rcases hsupp_p with ⟨⟨B', out', ev⟩, hsupp_pool, heq⟩
    cases heq
    obtain ⟨hstc'_val, hstc'_pool⟩ :=
      bbgnTreeStep_support_props (hch_val (r 0)) (fun k ↦ r k.succ) hsupp_c
    let ch' := Function.update ch (r 0) stc'
    let op : PoolOp (Fin n) := Option.elim' .overflow .shrink out_c
    have hch'_coord : ∀ c : Fin Δ, ∀ s ∈ (ch' c).exportedPool, S s 0 = c := by
      intro c s hs
      by_cases hc : c = r 0
      · subst hc
        simp only [ch', Function.update_self] at hs
        cases out_c with
        | none => rw [hstc'_pool.2] at hs; exact absurd hs (Finset.notMem_empty s)
        | some sc =>
          rw [hstc'_pool.2] at hs
          exact hch_coord (r 0) s (Finset.mem_of_mem_erase hs)
      · simp only [ch', Function.update_of_ne hc] at hs
        exact hch_coord c s hs
    have hop : op.ValidAt (BBGNState.childUnion ch) := by
      cases out_c with
      | none => trivial
      | some sc => exact Finset.mem_biUnion.2 ⟨r 0, Finset.mem_univ _, hstc'_pool.1⟩
    have hnext_union : BBGNState.childUnion ch' = op.nextPool (BBGNState.childUnion ch) := by
      cases out_c with
      | none =>
        dsimp only [op, Option.elim']
        rw [PoolOp.nextPool_overflow]
        ext j
        simp only [BBGNState.childUnion_eq, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, hc⟩
          by_cases hcr : c = r 0
          · subst hcr; simp only [ch', Function.update_self, hstc'_pool.2] at hc
            exact absurd hc (Finset.notMem_empty j)
          · simp only [ch', Function.update_of_ne hcr] at hc; exact ⟨c, hc⟩
        · rintro ⟨c, hc⟩
          by_cases hcr : c = r 0
          · subst hcr; rw [hstc'_pool.1] at hc; exact absurd hc (Finset.notMem_empty j)
          · exact ⟨c, by simp [ch', Function.update_of_ne hcr, hc]⟩
      | some sc =>
        dsimp only [op, Option.elim']
        rw [PoolOp.nextPool_shrink]
        ext j
        simp only [BBGNState.childUnion_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨c, hc⟩
          by_cases hcr : c = r 0
          · subst hcr
            simp only [ch', Function.update_self, hstc'_pool.2, Finset.mem_erase] at hc
            exact ⟨hc.1, r 0, hc.2⟩
          · simp only [ch', Function.update_of_ne hcr] at hc
            have hjne : j ≠ sc := by
              intro hjeq; subst hjeq
              exact hcr ((hch_coord c j hc).symm.trans (hch_coord (r 0) j hstc'_pool.1))
            exact ⟨hjne, c, hc⟩
        · rintro ⟨hjne, c, hc⟩
          by_cases hcr : c = r 0
          · subst hcr
            exact ⟨r 0, by simp [ch', Function.update_self, hstc'_pool.2, hjne, hc]⟩
          · exact ⟨c, by simp [ch', Function.update_of_ne hcr, hc]⟩
    have hsupp_pool' : (B', out', ev) ∈ (bbgnPoolStep (BBGNState.childUnion ch) B op).support := by
      cases out_c <;> exact hsupp_pool
    obtain ⟨hB'_sub, hout_props, _⟩ := bbgnPoolStep_support_props hBP hop hsupp_pool'
    refine ⟨⟨fun c ↦ ?_, hch'_coord, hnext_union ▸ hB'_sub⟩, ?_⟩
    · by_cases hc : c = r 0
      · subst hc; simpa [ch'] using hstc'_val
      · simp [Function.update_of_ne hc, hch_val c]
    · cases out' with
      | none =>
        simp only [BBGNState.exportedPool_succ]
        rw [hnext_union]
        exact hout_props
      | some s' =>
        simp only [BBGNState.exportedPool_succ]
        rw [hnext_union]
        exact hout_props

/-- Equivariance of `bbgnTreeStep` under any permutation `τ : Equiv.Perm (Fin n)`. -/
lemma bbgnTreeStep_mapEquiv {Δ n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ∀ {h : ℕ} (st : BBGNState Δ h n) (r : Fin h → Fin Δ),
      bbgnTreeStep (st.mapEquiv τ) r =
        (bbgnTreeStep st r).map fun x ↦ (x.1.mapEquiv τ, x.2.map τ)
  | 0, avail, _ => by
    unfold bbgnTreeStep BBGNState.mapEquiv
    by_cases hne : avail.Nonempty
    · have hne' : (avail.map τ.toEmbedding).Nonempty :=
        Finset.Nonempty.map (f := τ.toEmbedding) hne
      simp only [hne, hne', ↓reduceDIte, PMF.map_comp]
      ext y
      simp only [PMF.map_apply, uniformOfFinset_apply, Function.comp_apply, Finset.card_map]
      rw [← Equiv.tsum_eq τ]
      refine tsum_congr fun s ↦ ?_
      have hpair : ((avail.map τ.toEmbedding).erase (τ s), some (τ s)) =
          ((avail.erase s).map τ.toEmbedding, (some s).map τ) := by
        refine Prod.ext ?_ rfl
        ext z; simp [Finset.mem_erase]
      rw [hpair]
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
      split_ifs <;> rfl
    · have he : avail = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst he
      simp
  | h + 1, (ch, B), r => by
    dsimp only [bbgnTreeStep, BBGNState.mapEquiv]
    have hunion : BBGNState.childUnion (fun c ↦ (ch c).mapEquiv τ) =
        (BBGNState.childUnion ch).map τ.toEmbedding := by
      ext j
      simp [BBGNState.childUnion_eq, BBGNState.exportedPool_mapEquiv]
    rw [hunion, bbgnTreeStep_mapEquiv τ (ch (r 0)) (fun k ↦ r k.succ), PMF.bind_map, PMF.map_bind]
    congr 1
    funext ⟨stc', out_c⟩
    dsimp only [Function.comp_apply]
    cases out_c with
    | none =>
      have hpool := bbgnPoolStep_map_equiv τ (BBGNState.childUnion ch) B .overflow
      dsimp only at hpool
      simp only [Option.map_none]
      rw [hpool, PMF.map_comp, PMF.map_comp]
      congr 1
      funext ⟨B', out', ev⟩
      refine Prod.ext (Prod.ext (funext fun c ↦ ?_) rfl) rfl
      by_cases hc : c = r 0
      · subst hc; simp
      · simp [Function.update_of_ne hc]
    | some s =>
      have hpool := bbgnPoolStep_map_equiv τ (BBGNState.childUnion ch) B (.shrink s)
      dsimp only at hpool
      simp only [Option.map_some]
      rw [hpool, PMF.map_comp, PMF.map_comp]
      congr 1
      funext ⟨B', out', ev⟩
      refine Prod.ext (Prod.ext (funext fun c ↦ ?_) rfl) rfl
      by_cases hc : c = r 0
      · subst hc; simp
      · simp [Function.update_of_ne hc]

private noncomputable def bbgnInit {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (S : Fin n → HSTLeaf Δ h α hα) : PMF (BBGNState Δ h n) :=
  PMF.pure (BBGNState.init Δ (fun j ↦ (S j).coords) Finset.univ)

private noncomputable def bbgnStep {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (t : Fin n) (_ : Fin n → HSTLeaf Δ h α hα) (st : BBGNState Δ h n)
    (r : HSTLeaf Δ h α hα) : PMF (Fin n × BBGNState Δ h n) :=
  (bbgnTreeStep st r.coords).map fun x ↦ (x.2.getD t, x.1)

private lemma bbgn_prefix_inv {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (S R : Fin n → HSTLeaf Δ h α hα) :
    ∀ (k : ℕ) (hk : k ≤ n) (m : Fin k → Fin n) (st : BBGNState Δ h n),
      (m, st) ∈ (runPrefix bbgnInit bbgnStep S R k hk).support →
      st.Valid (fun j ↦ (S j).coords) ∧ Function.Injective m ∧
      (∀ j : Fin n, j ∈ st.exportedPool ↔ ∀ i : Fin k, m i ≠ j) := by
  intro k
  induction k with
  | zero =>
    intro hk m st hmem
    rw [runPrefix_zero, bbgnInit, pmf_map_pure', PMF.mem_support_pure_iff] at hmem
    cases hmem
    refine ⟨BBGNState.valid_init _ _, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    simp [BBGNState.exportedPool_init]
  | succ k ih =>
    intro hk m st hmem
    rw [runPrefix_succ, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨m₀, st₀⟩, hmem₀, hmem1⟩
    dsimp only at hmem1
    rw [bbgnStep, PMF.map_comp, PMF.mem_support_map_iff] at hmem1
    rcases hmem1 with ⟨⟨st', out⟩, hsupp, heq⟩
    cases heq
    obtain ⟨hval₀, hinj₀, hcomp₀⟩ := ih (Nat.le_of_succ_le hk) m₀ st₀ hmem₀
    obtain ⟨hval', hpool'⟩ := bbgnTreeStep_support_props hval₀ (R ⟨k, hk⟩).coords hsupp
    have hcard_pos : 0 < st₀.exportedPool.card := by
      have hcard_img : (Finset.univ.image m₀).card = k := by
        rw [Finset.card_image_of_injective _ hinj₀, Finset.card_univ, Fintype.card_fin]
      have hcomp_eq : st₀.exportedPool = Finset.univ \ Finset.univ.image m₀ := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
        exact hcomp₀ j
      rw [hcomp_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hcard_img]
      omega
    cases out with
    | none =>
      rw [hpool'.1] at hcard_pos
      exact absurd hcard_pos (by simp)
    | some s =>
      obtain ⟨hs_in, hpool_eq⟩ := hpool'
      have hs_fresh : ∀ i : Fin k, m₀ i ≠ s := (hcomp₀ s).1 hs_in
      refine ⟨hval', ?_, fun j ↦ ?_⟩
      · intro a b
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
          intro hab
        · rfl
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, Option.getD_some] at hab
          exact absurd hab.symm (hs_fresh b')
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, Option.getD_some] at hab
          exact absurd hab (hs_fresh a')
        · simp only [Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hinj₀ hab)
      · rw [hpool_eq, Finset.mem_erase, hcomp₀ j]
        constructor
        · rintro ⟨hjs, hall⟩ i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simpa [Fin.snoc_last] using Ne.symm hjs
          · simpa [Fin.snoc_castSucc] using hall i'
        · intro hall
          refine ⟨Ne.symm (by simpa [Fin.snoc_last] using hall (Fin.last k)), fun i' ↦ ?_⟩
          simpa [Fin.snoc_castSucc] using hall i'.castSucc

/-- **The causal BBGN online matching algorithm** on `HSTLeaf Δ h α hα` (`n` servers/requests). -/
noncomputable def bbgnAlg {Δ h : ℕ} {α : ℝ} {hα : 1 ≤ α} (n : ℕ) :
    OnlineMatchingAlg (HSTLeaf Δ h α hα) n where
  State := BBGNState Δ h n
  init := bbgnInit
  step := bbgnStep
  valid S R f hf := by
    rw [runSeq_eq, PMF.mem_support_map_iff] at hf
    rcases hf with ⟨⟨m, st⟩, hmem, rfl⟩
    have hinj := (bbgn_prefix_inv S R n le_rfl m st hmem).2.1
    exact (Fintype.bijective_iff_injective_and_card m).2 ⟨hinj, rfl⟩

/-- Distributional server-permutation equivariance of `bbgnAlg`. -/
theorem bbgnAlg_run_comp_perm {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (S R : Fin n → HSTLeaf Δ h α hα) (τ : Equiv.Perm (Fin n)) :
    (bbgnAlg (Δ := Δ) (h := h) (α := α) (hα := hα) n).run S R =
      ((bbgnAlg (Δ := Δ) (h := h) (α := α) (hα := hα) n).run (S ∘ τ) R).map
        (fun f ↦ τ ∘ f) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      (runPrefix bbgnInit bbgnStep (S ∘ τ) R k hk).map
        (fun p ↦ (τ ∘ p.1, p.2.mapEquiv τ)) =
      runPrefix bbgnInit bbgnStep S R k hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [runPrefix_zero, runPrefix_zero, bbgnInit, bbgnInit, pmf_map_pure', pmf_map_pure',
        pmf_map_pure']
      congr 1
      refine Prod.ext (funext fun i ↦ Fin.elim0 i) ?_
      have hinit := BBGNState.init_comp_perm τ (fun j ↦ (S j).coords) Finset.univ
      rw [Finset.map_univ_equiv] at hinit
      exact hinit
    | succ k ih =>
      intro hk
      rw [runPrefix_succ, runPrefix_succ, ← ih (Nat.le_of_succ_le hk), PMF.bind_map, PMF.map_bind]
      refine pmf_bind_congr_support _ _ _ fun ⟨m, st⟩ hmem ↦ ?_
      obtain ⟨hval, hinj, hcomp⟩ := bbgn_prefix_inv (S ∘ τ) R k (Nat.le_of_succ_le hk) m st hmem
      have hne_pool : st.exportedPool.Nonempty := by
        have hcard_img : (Finset.univ.image m).card = k := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have hcomp_eq : st.exportedPool = Finset.univ \ Finset.univ.image m := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
          exact hcomp j
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have h0 : st.exportedPool.card = 0 := by rw [he]; rfl
        rw [hcomp_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hcard_img] at h0
        omega
      dsimp only [bbgnStep, Function.comp_apply]
      rw [bbgnTreeStep_mapEquiv τ st (R ⟨k, hk⟩).coords]
      simp only [PMF.map_comp]
      refine pmf_map_congr_support _ _ _ fun ⟨st', out⟩ hsupp ↦ ?_
      have hout_some : ∃ s, out = some s := by
        cases out with
        | some s => exact ⟨s, rfl⟩
        | none =>
          have h0 := (bbgnTreeStep_support_props hval (R ⟨k, hk⟩).coords hsupp).2.1
          exact absurd h0 (Finset.nonempty_iff_ne_empty.1 hne_pool)
      rcases hout_some with ⟨s, rfl⟩
      dsimp only [Function.comp_apply, Option.map_some, Option.getD_some]
      refine Prod.ext (funext fun i ↦ ?_) rfl
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  rw [OnlineMatchingAlg.run_eq, OnlineMatchingAlg.run_eq, runSeq_eq, runSeq_eq]
  change PMF.map Prod.fst (runPrefix bbgnInit bbgnStep S R n le_rfl) =
    PMF.map (fun f ↦ τ ∘ f) (PMF.map Prod.fst (runPrefix bbgnInit bbgnStep (S ∘ τ) R n le_rfl))
  rw [← hpref n le_rfl, PMF.map_comp, PMF.map_comp]
  rfl

/-- `bbgnAlg` is server-permutation invariant (`ServerPermInvariant`). -/
theorem serverPermInvariant_bbgnAlg {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α} :
    ServerPermInvariant (bbgnAlg (Δ := Δ) (h := h) (α := α) (hα := hα) n) := by
  intro S R τ
  rw [algCost_eq, algCost_eq, bbgnAlg_run_comp_perm S R τ, sum_map_mul]
  rfl

/-- Expected HST cost accumulated by running `bbgnTreeStep` sequentially on request list `qs`
starting from state `st`. -/
noncomputable def bbgnTreeCost {Δ n : ℕ} (h : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (S : Fin n → Fin h → Fin Δ) (st : BBGNState Δ h n) : List (Fin h → Fin Δ) → ℝ
  | [] => 0
  | r :: rest =>
    ∑ x : BBGNState Δ h n × Option (Fin n),
      (bbgnTreeStep st r x).toReal *
        ((match x.2 with
          | some s => dist (⟨S s⟩ : HSTLeaf Δ h α hα) ⟨r⟩
          | none => 0) +
          bbgnTreeCost h α hα S x.1 rest)

lemma bbgnTreeCost_nil {Δ n : ℕ} (h : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (S : Fin n → Fin h → Fin Δ) (st : BBGNState Δ h n) :
    bbgnTreeCost h α hα S st [] = 0 := by rfl

lemma bbgnTreeCost_cons {Δ n : ℕ} (h : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (S : Fin n → Fin h → Fin Δ) (st : BBGNState Δ h n)
    (r : Fin h → Fin Δ) (rest : List (Fin h → Fin Δ)) :
    bbgnTreeCost h α hα S st (r :: rest) =
      ∑ x : BBGNState Δ h n × Option (Fin n),
        (bbgnTreeStep st r x).toReal *
          ((match x.2 with
            | some s => dist (⟨S s⟩ : HSTLeaf Δ h α hα) ⟨r⟩
            | none => 0) +
            bbgnTreeCost h α hα S x.1 rest) := by rfl

lemma bbgnTreeCost_zero {Δ n : ℕ} (α : ℝ) (hα : 1 ≤ α)
    (S : Fin n → Fin 0 → Fin Δ) (st : BBGNState Δ 0 n) (qs : List (Fin 0 → Fin Δ)) :
    bbgnTreeCost 0 α hα S st qs = 0 := by
  induction qs generalizing st with
  | nil => rfl
  | cons r rest ih =>
    rw [bbgnTreeCost_cons]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [ih x.1, add_zero]
    cases x.2 with
    | none => simp
    | some s =>
      have heq : (⟨S s⟩ : HSTLeaf Δ 0 α hα) = ⟨r⟩ := HSTLeaf.ext (funext fun i ↦ Fin.elim0 i)
      simp [heq]

/-- `algCost (bbgnAlg n) S R` equals `bbgnTreeCost` on `List.ofFn (R ·).coords`. -/
lemma algCost_bbgnAlg_eq_bbgnTreeCost {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (S R : Fin n → HSTLeaf Δ h α hα) :
    algCost (bbgnAlg n) S R =
      bbgnTreeCost h α hα (fun j ↦ (S j).coords)
        (BBGNState.init Δ (fun j ↦ (S j).coords) Finset.univ)
        (List.ofFn fun i : Fin n ↦ (R i).coords) := by
  let S' : Fin n → Fin h → Fin Δ := fun j ↦ (S j).coords
  let prefCost : (k : ℕ) → (hk : k ≤ n) → ℝ := fun k hk ↦
    ∑ p : (Fin k → Fin n) × BBGNState Δ h n,
      (runPrefix bbgnInit bbgnStep S R k hk p).toReal *
        ((∑ i : Fin k, dist (S (p.1 i)) (R ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) +
          bbgnTreeCost h α hα S' p.2
            (List.ofFn fun i : Fin (n - k) ↦ (R ⟨k + i.1, by omega⟩).coords))
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ n),
      prefCost k (Nat.le_of_succ_le hk) = prefCost (k + 1) hk := by
    intro k hk
    dsimp only [prefCost]
    rw [runPrefix_succ, sum_bind_mul]
    refine Finset.sum_congr rfl fun ⟨m, st⟩ _ ↦ ?_
    by_cases h0 : runPrefix bbgnInit bbgnStep S R k (Nat.le_of_succ_le hk) (m, st) = 0
    · simp [h0]
    · congr 1
      have hmem := (PMF.mem_support_iff _ _).2 h0
      obtain ⟨hval, hinj, hcomp⟩ := bbgn_prefix_inv S R k (Nat.le_of_succ_le hk) m st hmem
      have hne_pool : st.exportedPool.Nonempty := by
        have hcard_img : (Finset.univ.image m).card = k := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have hcomp_eq : st.exportedPool = Finset.univ \ Finset.univ.image m := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
          exact hcomp j
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have hc0 : st.exportedPool.card = 0 := by rw [he]; rfl
        rw [hcomp_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hcard_img] at hc0
        omega
      have hlist : (List.ofFn fun i : Fin (n - k) ↦ (R ⟨k + i.1, by omega⟩).coords) =
          (R ⟨k, hk⟩).coords ::
            List.ofFn fun i : Fin (n - (k + 1)) ↦ (R ⟨k + 1 + i.1, by omega⟩).coords := by
        have hlen : n - k = (n - (k + 1)) + 1 := by omega
        refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
        · simp [hlen]
        · cases i with
          | zero => simp
          | succ i =>
            simp only [List.length_ofFn] at h1
            simp only [List.getElem_ofFn, List.getElem_cons_succ]
            have hidx : (⟨k + (i + 1), by omega⟩ : Fin n) = ⟨k + 1 + i, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
      rw [hlist, bbgnTreeCost_cons]
      dsimp only [bbgnStep]
      rw [PMF.map_comp, sum_map_mul]
      have hconst :
          ∑ i : Fin k, dist (S (m i)) (R ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) =
          ∑ x : BBGNState Δ h n × Option (Fin n),
            (bbgnTreeStep st (R ⟨k, hk⟩).coords x).toReal *
              ∑ i : Fin k,
                dist (S (m i)) (R ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) := by
        rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨st', out⟩ _ ↦ ?_
      by_cases h0' : bbgnTreeStep st (R ⟨k, hk⟩).coords (st', out) = 0
      · simp [h0']
      · rw [← mul_add]
        congr 1
        have hsupp := (PMF.mem_support_iff _ _).2 h0'
        have hout_some : ∃ s, out = some s := by
          cases out with
          | some s => exact ⟨s, rfl⟩
          | none =>
            have he := (bbgnTreeStep_support_props hval (R ⟨k, hk⟩).coords hsupp).2.1
            exact absurd he (Finset.nonempty_iff_ne_empty.1 hne_pool)
        rcases hout_some with ⟨s, rfl⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Option.getD_some, Function.comp_apply,
          Fin.val_castSucc, Fin.val_last]
        have hdist_eq : dist (⟨S' s⟩ : HSTLeaf Δ h α hα) ⟨(R ⟨k, hk⟩).coords⟩ =
            dist (S s) (R ⟨k, hk⟩) := rfl
        rw [hdist_eq]
        ring
  have hall : ∀ (k : ℕ) (hk : k ≤ n), prefCost 0 (Nat.zero_le n) = prefCost k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (ih (Nat.le_of_succ_le hk)).trans (hstep k hk)
  have h0_eq : prefCost 0 (Nat.zero_le n) =
      bbgnTreeCost h α hα S' (BBGNState.init Δ S' Finset.univ)
        (List.ofFn fun i : Fin n ↦ (R i).coords) := by
    dsimp only [prefCost]
    rw [runPrefix_zero, bbgnInit, pmf_map_pure',
      Finset.sum_eq_single (Fin.elim0, BBGNState.init Δ S' Finset.univ)]
    · change (PMF.pure (Fin.elim0, BBGNState.init Δ S' Finset.univ)
          (Fin.elim0, BBGNState.init Δ S' Finset.univ)).toReal *
        ((∑ i : Fin 0, dist (S (Fin.elim0 i)) (R ⟨i.1, _⟩)) +
          bbgnTreeCost h α hα S' (BBGNState.init Δ S' Finset.univ)
            (List.ofFn fun i : Fin (n - 0) ↦ (R ⟨0 + i.1, by omega⟩).coords)) = _
      simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Finset.univ_eq_empty,
        Finset.sum_empty, zero_add]
      congr 1
    · intro p _ hp
      have hp' : p ≠ (Fin.elim0, BBGNState.init Δ (fun j ↦ (S j).coords) Finset.univ) := hp
      simp [PMF.pure_apply, hp']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hn_eq : prefCost n le_rfl = algCost (bbgnAlg n) S R := by
    rw [algCost_eq, OnlineMatchingAlg.run_eq, runSeq_eq]
    change prefCost n le_rfl = ∑ f : Fin n → Fin n,
      (PMF.map Prod.fst (runPrefix bbgnInit bbgnStep S R n le_rfl) f).toReal *
        ∑ i : Fin n, dist (S (f i)) (R i)
    rw [sum_map_mul]
    dsimp only [prefCost]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hnil : (List.ofFn fun i : Fin (n - n) ↦ (R ⟨n + i.1, by omega⟩).coords) = [] := by simp
    rw [hnil, bbgnTreeCost_nil, add_zero]
  rw [← hn_eq, ← hall n le_rfl, h0_eq]

end BBGNConstruction

end Papers.arxiv_2510_20288
