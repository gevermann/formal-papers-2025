module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13083.LocalGibbs
public import Papers.arxiv_2508_13083.ParallelAnnealing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Batch Protocol Collection and Paired-Product Sample Indexing

This module provides reusable Congested Clique batching infrastructure shared by the general
local Gibbs counting corollary (`CountingCorollaries.lean`) and the fast hardcore counting
corollary (`HardcoreFast.lean`) for Joshua Z. Sobel, *Congested Clique Counting for Local Gibbs
Distributions* (`arXiv:2508.13083`).

## Main definitions

* `Papers.arxiv_2508_13083.seqCollect`: sequential composition collecting outputs of `B`
  independent randomized Congested Clique batches on the same input.
* `Papers.arxiv_2508_13083.batchCount`, `Papers.arxiv_2508_13083.annealingBatchTemp`,
  `Papers.arxiv_2508_13083.extractWV`: batching of the `2 · L · M` paired-product annealing
  samples into `⌈2 · L · M / n⌉` batches of `n` parallel chains.
* `Papers.arxiv_2508_13083.reconstructGraph`, `Papers.arxiv_2508_13083.tightenMaxEnergy`,
  `Papers.arxiv_2508_13083.liftInitProtocol`: graph reconstruction, Hamiltonian bound
  tightening, and message-alphabet lifting helpers.

## Main results

* `Papers.arxiv_2508_13083.seqCollect_rounds`,
  `Papers.arxiv_2508_13083.seqCollect_runPMF_of_map`: round complexity and exact product
  distribution of multi-batch sequential execution.
* `Papers.arxiv_2508_13083.pi_map_extractWV`: exact pushforward of batched product samples to
  the paired-product estimator distribution.
* `Papers.arxiv_2508_13083.distributedMH_congr`: congruence of `distributedMH` under matching
  vertex and edge potentials.
-/

public section

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Papers.arxiv_2508_13083

/-! ### Sequential Multi-Batch Collection (`seqCollect`) -/

section SeqCollect

private theorem pi_fin_snoc {B : ℕ} {α : Fin (B + 1) → Type} [∀ b, Finite (α b)]
    (q : ∀ b, PMF (α b)) :
    pi q =
      (pi fun b : Fin B ↦ q b.castSucc).bind fun xs ↦
        (q (Fin.last B)).map (Fin.snoc xs) := by
  classical
  ext y
  rw [pi_apply, Fin.prod_univ_castSucc, PMF.bind_apply]
  have hsnoc_iff : ∀ (xs : ∀ b : Fin B, α b.castSucc) (x : α (Fin.last B)),
      y = Fin.snoc xs x ↔ (xs = fun b : Fin B ↦ y b.castSucc) ∧ x = y (Fin.last B) := by
    intro xs x
    constructor
    · intro h
      subst h
      exact ⟨funext fun b ↦ by simp, by simp⟩
    · rintro ⟨rfl, rfl⟩
      funext b
      refine Fin.lastCases ?_ ?_ b
      · simp
      · intro i; simp
  have hinner : ∀ xs : ∀ b : Fin B, α b.castSucc,
      ((q (Fin.last B)).map (Fin.snoc xs)) y =
        if xs = fun b : Fin B ↦ y b.castSucc then q (Fin.last B) (y (Fin.last B)) else 0 := by
    intro xs
    rw [PMF.map_apply]
    by_cases hxs : xs = fun b : Fin B ↦ y b.castSucc
    · rw [ite_eq_left hxs]
      rw [tsum_eq_single (y (Fin.last B))]
      · rw [ite_eq_left ((hsnoc_iff xs (y (Fin.last B))).mpr ⟨hxs, rfl⟩)]
      · intro x hx
        rw [ite_eq_right]
        intro h; exact hx ((hsnoc_iff xs x).mp h).2
    · rw [ite_eq_right hxs]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      rw [ite_eq_right]
      intro h; exact hxs ((hsnoc_iff xs x).mp h).1
  simp_rw [hinner]
  rw [tsum_eq_single (fun b : Fin B ↦ y b.castSucc)]
  · rw [ite_eq_left rfl, pi_apply]
  · intro xs hxs
    rw [ite_eq_right hxs, mul_zero]

/-- Sequentially execute `B` randomized Congested Clique protocols on the same input `inp` with
independent fresh randomness per batch, collecting all `B` local outputs at each machine. -/
noncomputable def seqCollect {n : ℕ} {Input : Fin n → Type} {Msg : Type} {Out : Fin n → Type} :
    (B : ℕ) → (Fin B → RandCCProtocol.{0, 0, 0, 0, 0} n Input Msg Out) →
      RandCCProtocol.{0, 0, 0, 0, 0} n Input Msg (fun v ↦ Fin B → Out v)
  | 0, _ =>
      { Rand := fun _ ↦ PUnit
        finiteRand := fun _ ↦ inferInstanceAs (Finite PUnit)
        randPMF := fun _ ↦ PMF.pure PUnit.unit
        protocol :=
          { rounds := 0
            State := fun _ ↦ PUnit
            init := fun _ _ ↦ PUnit.unit
            send := fun k ↦ Fin.elim0 k
            step := fun k ↦ Fin.elim0 k
            out := fun _ _ b ↦ Fin.elim0 b } }
  | B + 1, P =>
      let prev := seqCollect B (fun b ↦ P b.castSucc)
      let p1 : RandCCProtocol.{0, 0, 0, 0, 0} n Input Msg
          (fun v ↦ Input v × (Fin B → Out v)) := prev.withInput
      let p2 : RandCCProtocol.{0, 0, 0, 0, 0} n (fun v ↦ Input v × (Fin B → Out v)) Msg
          (fun v ↦ Fin (B + 1) → Out v) :=
        ((P (Fin.last B)).comapInput (fun _ x ↦ x.1)).withInput.mapOut fun _ y ↦
          Fin.snoc y.1.2 y.2
      p1.seq p2

theorem seqCollect_rounds {n : ℕ} {Input : Fin n → Type} {Msg : Type} {Out : Fin n → Type}
    (B : ℕ) (P : Fin B → RandCCProtocol.{0, 0, 0, 0, 0} n Input Msg Out) :
    (seqCollect B P).rounds = ∑ b : Fin B, (P b).rounds := by
  induction B with
  | zero =>
    rw [seqCollect, RandCCProtocol.rounds_eq]
    simp
  | succ B ih =>
    unfold seqCollect
    dsimp only
    rw [RandCCProtocol.rounds_seq, RandCCProtocol.rounds_withInput, RandCCProtocol.rounds_mapOut,
      RandCCProtocol.rounds_withInput, RandCCProtocol.rounds_comapInput, ih,
      Fin.sum_univ_castSucc]

theorem seqCollect_runPMF_of_map {n : ℕ} {Input : Fin n → Type} {Msg : Type}
    {Out : Fin n → Type}
    (B : ℕ) (P : Fin B → RandCCProtocol.{0, 0, 0, 0, 0} n Input Msg Out)
    (inp : ∀ v, Input v)
    {α : Fin B → Type} [∀ b, Finite (α b)]
    (ν : ∀ b, PMF (α b)) (f : ∀ b, α b → ∀ v, Out v)
    (hP : ∀ b, (P b).runPMF inp = (ν b).map (f b)) :
    (seqCollect B P).runPMF inp =
      (pi ν).map (fun xs v b ↦ f b (xs b) v) := by
  induction B with
  | zero =>
    have hpi0 : pi ν = PMF.pure (fun b : Fin 0 ↦ Fin.elim0 b) := by
      ext xs
      rw [pi_apply, PMF.pure_apply]
      have hxs : xs = fun b : Fin 0 ↦ Fin.elim0 b := funext fun b ↦ Fin.elim0 b
      subst hxs
      simp
    have hpiUnit : pi (fun _ : Fin n ↦ PMF.pure (PUnit.unit : PUnit.{1})) =
        PMF.pure (fun _ : Fin n ↦ (PUnit.unit : PUnit.{1})) := by
      ext t
      rw [pi_apply, PMF.pure_apply]
      have ht : t = fun _ ↦ (PUnit.unit : PUnit.{1}) := funext fun v ↦ by cases t v; rfl
      subst ht
      simp
    rw [seqCollect, RandCCProtocol.runPMF_eq]
    dsimp only
    have hrun0' :
        (fun t : ∀ _ : Fin n, PUnit.{1} ↦
          ({ rounds := 0
             State := fun _ ↦ PUnit.{1}
             init := fun _ _ ↦ PUnit.unit
             send := fun k ↦ Fin.elim0 k
             step := fun k ↦ Fin.elim0 k
             out := fun _ _ b ↦ Fin.elim0 b } :
            CCProtocol.{0, 0, 0, 0} n (fun v ↦ Input v × PUnit.{1}) Msg
              (fun v ↦ Fin 0 → Out v)).run (fun v ↦ (inp v, t v))) =
          fun _ _ b ↦ Fin.elim0 b := by
      funext _ v b; exact Fin.elim0 b
    rw [hrun0', hpiUnit, hpi0, PMF.pure_map, PMF.pure_map]
    congr 1
    funext v b
    exact Fin.elim0 b
  | succ B ih =>
    unfold seqCollect
    dsimp only
    rw [RandCCProtocol.runPMF_seq, RandCCProtocol.runPMF_withInput, PMF.bind_map]
    have hp2 : ∀ out : ∀ v, Fin B → Out v,
        ((((P (Fin.last B)).comapInput (fun _ x ↦ x.1)).withInput.mapOut
          (fun _ y ↦ Fin.snoc y.1.2 y.2)).runPMF (fun v ↦ (inp v, out v))) =
        (ν (Fin.last B)).map fun x v ↦
          Fin.snoc (α := fun _ ↦ Out v) (out v) (f (Fin.last B) x v) := by
      intro out
      rw [RandCCProtocol.runPMF_mapOut, RandCCProtocol.runPMF_withInput,
        RandCCProtocol.runPMF_comapInput, hP (Fin.last B), PMF.map_comp, PMF.map_comp]
      rfl
    have hfn :
        ((((P (Fin.last B)).comapInput (fun _ x ↦ x.1)).withInput.mapOut
            (fun _ y ↦ Fin.snoc y.1.2 y.2)).runPMF ∘
          fun (out : ∀ v, Fin B → Out v) v ↦ (inp v, out v)) =
        fun out ↦ (ν (Fin.last B)).map fun x v ↦
          Fin.snoc (α := fun _ ↦ Out v) (out v) (f (Fin.last B) x v) :=
      funext hp2
    rw [hfn]
    rw [ih (fun b ↦ P b.castSucc) (fun b ↦ ν b.castSucc) (fun b ↦ f b.castSucc)
      (fun b ↦ hP b.castSucc), PMF.bind_map, pi_fin_snoc ν, PMF.map_bind]
    congr 1
    funext xs
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp]
    refine congrArg (PMF.map · (ν (Fin.last B))) ?_
    funext x v b
    dsimp only [Function.comp_apply]
    refine Fin.lastCases ?_ ?_ b
    · rw [Fin.snoc_last, Fin.snoc_last]
    · intro i
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

end SeqCollect

/-! ### Batching Paired-Product Annealing Samples into `n`-Chain Batches -/

section BatchIndexing

/-- Number of batches of size `n` needed to cover `total` samples: `⌈total / n⌉`. -/
def batchCount (total n : ℕ) : ℕ :=
  (total + n - 1) / n

theorem le_batchCount_mul {total n : ℕ} (hn : 1 ≤ n) :
    total ≤ batchCount total n * n := by
  unfold batchCount
  have hmod := Nat.div_add_mod (total + n - 1) n
  rw [Nat.mul_comm] at hmod
  have hlt := Nat.mod_lt (total + n - 1) (by omega : 0 < n)
  omega

theorem batchCount_le_div_add_one (total : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (batchCount total n : ℝ) ≤ (total : ℝ) / (n : ℝ) + 1 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnat : batchCount total n * n ≤ total + n := by
    unfold batchCount
    have h1 := Nat.div_mul_le_self (total + n - 1) n
    omega
  have hR : (batchCount total n : ℝ) * (n : ℝ) ≤ (total : ℝ) + (n : ℝ) := by
    exact_mod_cast hnat
  have hrhs : ((total : ℝ) / (n : ℝ) + 1) * (n : ℝ) = (total : ℝ) + (n : ℝ) := by
    field_simp
  rw [← mul_le_mul_iff_left₀ hnPos]
  linarith

/-- Canonical linear index `< 2 * L * K` of sample `(side, r, i)` in the paired-product
estimator (`side = false` for `W`, `side = true` for `V`). -/
def annealingSampleIdx (L K : ℕ) (side : Bool) (r : Fin K) (i : Fin L) : ℕ :=
  (if side then L * K else 0) + r.1 * L + i.1

theorem annealingSampleIdx_lt {L K : ℕ} (side : Bool) (r : Fin K) (i : Fin L) :
    annealingSampleIdx L K side r i < 2 * L * K := by
  unfold annealingSampleIdx
  have h1 : r.1 * L + i.1 < L * K := by
    have hr : r.1 + 1 ≤ K := r.2
    have hmul : (r.1 + 1) * L ≤ K * L := Nat.mul_le_mul_right L hr
    have hcomm : K * L = L * K := Nat.mul_comm K L
    have hring : (r.1 + 1) * L = r.1 * L + L := by ring
    omega
  have h2 : 2 * L * K = L * K + L * K := by ring
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] <;> omega

theorem annealingSampleIdx_injective (L K : ℕ) :
    Function.Injective (fun t : Bool × Fin K × Fin L ↦ annealingSampleIdx L K t.1 t.2.1 t.2.2) := by
  rintro ⟨s₁, r₁, i₁⟩ ⟨s₂, r₂, i₂⟩ h
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.2
  have hlt1 : r₁.1 * L + i₁.1 < L * K := by
    have hr : (r₁.1 + 1) * L ≤ K * L := Nat.mul_le_mul_right L r₁.2
    rw [Nat.mul_comm K L, Nat.add_mul, one_mul] at hr; omega
  have hlt2 : r₂.1 * L + i₂.1 < L * K := by
    have hr : (r₂.1 + 1) * L ≤ K * L := Nat.mul_le_mul_right L r₂.2
    rw [Nat.mul_comm K L, Nat.add_mul, one_mul] at hr; omega
  unfold annealingSampleIdx at h
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂ <;> simp_all <;> omega
  subst hs
  have hri : r₁.1 * L + i₁.1 = r₂.1 * L + i₂.1 := by
    cases s₁ <;> simp_all; omega
  have hi : i₁ = i₂ := by
    apply Fin.ext
    have hmod := congrArg (· % L) hri
    rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
  subst hi
  have hr : r₁ = r₂ := by
    apply Fin.ext
    have hmul : r₁.1 * L = r₂.1 * L := by omega
    exact Nat.eq_of_mul_eq_mul_right hL hmul
  subst hr
  rfl

/-- Batch index `b` holding sample `(side, r, i)` in `batchCount (annealingSampleCount n h A ε) n`
batches of `n` chains. -/
noncomputable def annealingBatchIdx {n h A : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (side : Bool) (r : Fin (annealingTrials ε)) (i : Fin (scheduleLen n h A)) :
    Fin (batchCount (annealingSampleCount n h A ε) n) :=
  ⟨annealingSampleIdx (scheduleLen n h A) (annealingTrials ε) side r i / n, by
    have hlt := annealingSampleIdx_lt side r i
    rw [← annealingSampleCount_eq_mul n h A ε] at hlt
    have hle := le_batchCount_mul (total := annealingSampleCount n h A ε) hn
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr (by omega)⟩

/-- Chain slot `ch : Fin n` holding sample `(side, r, i)` inside its batch. -/
noncomputable def annealingChainIdx {n h A : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (side : Bool) (r : Fin (annealingTrials ε)) (i : Fin (scheduleLen n h A)) : Fin n :=
  ⟨annealingSampleIdx (scheduleLen n h A) (annealingTrials ε) side r i % n,
    Nat.mod_lt _ (by omega)⟩

/-- Precomputed inverse temperature assigned to chain `ch` in batch `b` (lies in `[β₁, β₂]`). -/
noncomputable def annealingBatchTemp (n h A : ℕ) (β₁ β₂ ε : ℝ)
    (b : Fin (batchCount (annealingSampleCount n h A ε) n)) (ch : Fin n) : ℝ :=
  let L := scheduleLen n h A
  let K := annealingTrials ε
  let m := b.1 * n + ch.1
  have hL : 0 < L := lt_of_lt_of_le (by omega) (two_le_scheduleLen n h A)
  if m < L * K then
    scheduleTemp n h A β₁ β₂ (⟨m % L, Nat.mod_lt m hL⟩ : Fin L).castSucc
  else if m < 2 * L * K then
    scheduleTemp n h A β₁ β₂ (⟨(m - L * K) % L, Nat.mod_lt _ hL⟩ : Fin L).succ
  else
    β₁

theorem annealingBatchTemp_mem_Icc (n h A : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (ε : ℝ)
    (b : Fin (batchCount (annealingSampleCount n h A ε) n)) (ch : Fin n) :
    annealingBatchTemp n h A β₁ β₂ ε b ch ∈ Set.Icc β₁ β₂ := by
  unfold annealingBatchTemp
  dsimp only
  split_ifs
  · exact scheduleTemp_mem_Icc n h A hβ _
  · exact scheduleTemp_mem_Icc n h A hβ _
  · exact ⟨le_rfl, hβ⟩

theorem annealingBatchTemp_false {n h A : ℕ} (hn : 1 ≤ n) (β₁ β₂ ε : ℝ)
    (r : Fin (annealingTrials ε)) (i : Fin (scheduleLen n h A)) :
    annealingBatchTemp n h A β₁ β₂ ε (annealingBatchIdx hn false r i)
      (annealingChainIdx hn false r i) =
      scheduleTemp n h A β₁ β₂ i.castSucc := by
  unfold annealingBatchTemp annealingBatchIdx annealingChainIdx
  dsimp only
  have hm :
      annealingSampleIdx (scheduleLen n h A) (annealingTrials ε) false r i / n * n +
          annealingSampleIdx (scheduleLen n h A) (annealingTrials ε) false r i % n =
        r.1 * scheduleLen n h A + i.1 := by
    have hdiv := Nat.div_add_mod
      (annealingSampleIdx (scheduleLen n h A) (annealingTrials ε) false r i) n
    rw [Nat.mul_comm] at hdiv
    rw [hdiv]
    simp [annealingSampleIdx]
  have hlt : r.1 * scheduleLen n h A + i.1 < scheduleLen n h A * annealingTrials ε := by
    have hr : (r.1 + 1) * scheduleLen n h A ≤ annealingTrials ε * scheduleLen n h A :=
      Nat.mul_le_mul_right (scheduleLen n h A) r.2
    rw [Nat.mul_comm (annealingTrials ε), Nat.add_mul, one_mul] at hr
    omega
  simp only [hm, ite_eq_left hlt]
  congr 1
  apply Fin.ext
  change (r.1 * scheduleLen n h A + i.1) % scheduleLen n h A = i.1
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]

theorem annealingBatchTemp_true {n h A : ℕ} (hn : 1 ≤ n) (β₁ β₂ ε : ℝ)
    (r : Fin (annealingTrials ε)) (i : Fin (scheduleLen n h A)) :
    annealingBatchTemp n h A β₁ β₂ ε (annealingBatchIdx hn true r i)
      (annealingChainIdx hn true r i) =
      scheduleTemp n h A β₁ β₂ i.succ := by
  unfold annealingBatchTemp annealingBatchIdx annealingChainIdx
  dsimp only
  have hm :
      annealingSampleIdx (scheduleLen n h A) (annealingTrials ε) true r i / n * n +
          annealingSampleIdx (scheduleLen n h A) (annealingTrials ε) true r i % n =
        scheduleLen n h A * annealingTrials ε + r.1 * scheduleLen n h A + i.1 := by
    have hdiv := Nat.div_add_mod
      (annealingSampleIdx (scheduleLen n h A) (annealingTrials ε) true r i) n
    rw [Nat.mul_comm] at hdiv
    rw [hdiv]
    simp [annealingSampleIdx]
  have hlt : r.1 * scheduleLen n h A + i.1 < scheduleLen n h A * annealingTrials ε := by
    have hr : (r.1 + 1) * scheduleLen n h A ≤ annealingTrials ε * scheduleLen n h A :=
      Nat.mul_le_mul_right (scheduleLen n h A) r.2
    rw [Nat.mul_comm (annealingTrials ε), Nat.add_mul, one_mul] at hr
    omega
  have hnot : ¬ (scheduleLen n h A * annealingTrials ε + r.1 * scheduleLen n h A + i.1 <
      scheduleLen n h A * annealingTrials ε) := by omega
  have h2eq : 2 * scheduleLen n h A * annealingTrials ε =
      scheduleLen n h A * annealingTrials ε + scheduleLen n h A * annealingTrials ε := by ring
  have hlt2 : scheduleLen n h A * annealingTrials ε + r.1 * scheduleLen n h A + i.1 <
      2 * scheduleLen n h A * annealingTrials ε := by omega
  simp only [hm, ite_eq_right hnot, ite_eq_left hlt2]
  congr 2
  apply Fin.ext
  change (scheduleLen n h A * annealingTrials ε + r.1 * scheduleLen n h A + i.1 -
      scheduleLen n h A * annealingTrials ε) % scheduleLen n h A = i.1
  have hsub :
      scheduleLen n h A * annealingTrials ε + r.1 * scheduleLen n h A + i.1 -
          scheduleLen n h A * annealingTrials ε =
        r.1 * scheduleLen n h A + i.1 := by omega
  rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]

/-- Extract the paired `(W, V)` sample matrices from `B` batches of `n` samples. -/
noncomputable def extractWV {n h A : ℕ} (hn : 1 ≤ n) {ε : ℝ} {α : Type}
    (xs : Fin (batchCount (annealingSampleCount n h A ε) n) → Fin n → α) :
    (Fin (annealingTrials ε) → Fin (scheduleLen n h A) → α) ×
      (Fin (annealingTrials ε) → Fin (scheduleLen n h A) → α) :=
  (fun r i ↦ xs (annealingBatchIdx hn false r i) (annealingChainIdx hn false r i),
   fun r i ↦ xs (annealingBatchIdx hn true r i) (annealingChainIdx hn true r i))

/-- First (`W`) coordinate of `extractWV`. -/
theorem extractWV_fst {n h A : ℕ} (hn : 1 ≤ n) {ε : ℝ} {α : Type}
    (xs : Fin (batchCount (annealingSampleCount n h A ε) n) → Fin n → α)
    (r : Fin (annealingTrials ε)) (i : Fin (scheduleLen n h A)) :
    (extractWV hn xs).1 r i =
      xs (annealingBatchIdx hn false r i) (annealingChainIdx hn false r i) := by
  rfl

/-- Second (`V`) coordinate of `extractWV`. -/
theorem extractWV_snd {n h A : ℕ} (hn : 1 ≤ n) {ε : ℝ} {α : Type}
    (xs : Fin (batchCount (annealingSampleCount n h A ε) n) → Fin n → α)
    (r : Fin (annealingTrials ε)) (i : Fin (scheduleLen n h A)) :
    (extractWV hn xs).2 r i =
      xs (annealingBatchIdx hn true r i) (annealingChainIdx hn true r i) := by
  rfl

private theorem pi_map_comp_inj_uniform {ι₁ ι₂ α : Type} [Fintype ι₁] [Fintype ι₂] [Finite α]
    (p : ι₂ → PMF α) {e : ι₁ → ι₂} (he : Function.Injective e) :
    (pi p).map (fun x i ↦ x (e i)) = pi (fun i ↦ p (e i)) := by
  classical
  let _ := Fintype.ofFinite α
  ext y
  rw [PMF.map_apply, pi_apply, tsum_fintype]
  let S : Finset ι₂ := Finset.univ.image e
  let eCompl := {j : ι₂ // j ∉ S}
  let lift (rest : eCompl → α) : ι₂ → α := fun j ↦
    if hj : j ∈ S then y (Classical.choose (Finset.mem_image.mp hj)) else rest ⟨j, hj⟩
  have hlift_e : ∀ rest i, lift rest (e i) = y i := by
    intro rest i
    have hmem : e i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    dsimp only [lift]
    rw [dite_eq_left hmem]
    have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    exact congrArg y (he hspec)
  have hlift_not : ∀ rest (j : eCompl), lift rest j.1 = rest j := by
    intro rest j
    dsimp only [lift]
    exact dite_eq_right j.2
  have hsum_eq :
      (∑ x : ι₂ → α, if y = (fun i ↦ x (e i)) then pi p x else 0) =
        ∑ rest : eCompl → α, pi p (lift rest) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij lift ?_ ?_ ?_ ?_
    · intro rest _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ (hlift_e rest i).symm⟩
    · intro r₁ _ r₂ _ h
      funext j
      have hj := congrFun h j.1
      rwa [hlift_not, hlift_not] at hj
    · intro x hx
      have hxe : y = fun i ↦ x (e i) := (Finset.mem_filter.mp hx).2
      refine ⟨fun j ↦ x j.1, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j ∈ S
      · rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
        exact (hlift_e (fun k ↦ x k.1) i).trans (congrFun hxe i)
      · exact hlift_not (fun k ↦ x k.1) ⟨j, hj⟩
    · intro _ _; rfl
  have hcongr :
      (∑ x : ι₂ → α, if y = (fun i ↦ x (e i)) then pi p x else 0) =
        ∑ x : ι₂ → α, @ite _ (y = fun i ↦ x (e i)) (Classical.propDecidable _) (pi p x) 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 1
  rw [← hcongr, hsum_eq]
  have hprod_split : ∀ rest : eCompl → α,
      pi p (lift rest) = (∏ i : ι₁, p (e i) (y i)) * ∏ j : eCompl, p j.1 (rest j) := by
    intro rest
    rw [pi_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ j ∈ S)]
    congr 1
    · have hSf : Finset.univ.filter (fun j ↦ j ∈ S) = S := by ext j; simp
      rw [hSf, Finset.prod_image (fun a _ b _ h ↦ he h)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hlift_e]
    · rw [Finset.prod_subtype (Finset.univ.filter (fun j ↦ j ∉ S)) (p := (· ∉ S))
        (fun j ↦ by simp)]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hlift_not]
  simp_rw [hprod_split, ← Finset.mul_sum]
  have hrest_one : (∑ rest : eCompl → α, ∏ j : eCompl, p j.1 (rest j)) = 1 := by
    rw [← Fintype.prod_sum (fun (j : eCompl) (a : α) ↦ p j.1 a)]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    exact (tsum_fintype _).symm.trans (p j.1).tsum_coe
  rw [hrest_one, mul_one]

/-- Extracting the `(W, V)` sample matrices from independent batched product distributions yields
exactly the independent paired-product sample distribution consumed by
`simulatedAnnealingTheorem_approx`. -/
theorem pi_map_extractWV {n h A : ℕ} (hn : 1 ≤ n) {ε : ℝ} {α : Type} [Finite α]
    (μ : Fin (batchCount (annealingSampleCount n h A ε) n) → Fin n → PMF α) :
    (pi fun b ↦ pi (μ b)).map (extractWV hn (h := h) (A := A) (ε := ε)) =
      (pi fun r : Fin (annealingTrials ε) ↦
        pi fun i : Fin (scheduleLen n h A) ↦
          μ (annealingBatchIdx hn false r i) (annealingChainIdx hn false r i)).bind fun xW ↦
      (pi fun r : Fin (annealingTrials ε) ↦
        pi fun i : Fin (scheduleLen n h A) ↦
          μ (annealingBatchIdx hn true r i) (annealingChainIdx hn true r i)).map (xW, ·) := by
  classical
  let B := batchCount (annealingSampleCount n h A ε) n
  let L := scheduleLen n h A
  let K := annealingTrials ε
  let flat : (Fin B → Fin n → α) ≃ (Fin B × Fin n → α) :=
    { toFun := fun xs p ↦ xs p.1 p.2
      invFun := fun ys b ch ↦ ys (b, ch)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hflat : (pi fun b ↦ pi (μ b)).map flat = pi (fun p : Fin B × Fin n ↦ μ p.1 p.2) := by
    ext ys
    rw [PMF.map_apply, tsum_eq_single (flat.symm ys)]
    · rw [ite_eq_left (flat.apply_symm_apply ys).symm, pi_apply, pi_apply,
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [pi_apply]; rfl
    · intro xs hne
      rw [ite_eq_right]
      intro h; exact hne (flat.injective (h.symm.trans (flat.apply_symm_apply ys).symm))
  let embed : Bool × Fin K × Fin L → Fin B × Fin n := fun t ↦
    (annealingBatchIdx hn t.1 t.2.1 t.2.2, annealingChainIdx hn t.1 t.2.1 t.2.2)
  have hembed_inj : Function.Injective embed := by
    intro t₁ t₂ h
    have h1 := congrArg (fun p : Fin B × Fin n ↦ p.1.1 * n + p.2.1) h
    dsimp only [embed, annealingBatchIdx, annealingChainIdx] at h1
    have hd1 := Nat.div_add_mod (annealingSampleIdx L K t₁.1 t₁.2.1 t₁.2.2) n
    have hd2 := Nat.div_add_mod (annealingSampleIdx L K t₂.1 t₂.2.1 t₂.2.2) n
    rw [Nat.mul_comm] at hd1 hd2
    rw [hd1, hd2] at h1
    exact annealingSampleIdx_injective L K h1
  let split : (Bool × Fin K × Fin L → α) ≃ ((Fin K → Fin L → α) × (Fin K → Fin L → α)) :=
    { toFun := fun f ↦ (fun r i ↦ f (false, r, i), fun r i ↦ f (true, r, i))
      invFun := fun p t ↦ if t.1 then p.2 t.2.1 t.2.2 else p.1 t.2.1 t.2.2
      left_inv := fun f ↦ funext fun ⟨s, r, i⟩ ↦ by cases s <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcomp :
      (extractWV hn (h := h) (A := A) (ε := ε) (α := α)) =
        split ∘ (fun ys t ↦ ys (embed t)) ∘ flat := rfl
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, hflat,
    pi_map_comp_inj_uniform (fun p : Fin B × Fin n ↦ μ p.1 p.2) hembed_inj]
  ext ⟨xW, xV⟩
  rw [PMF.map_apply, tsum_eq_single (split.symm (xW, xV)),
    ite_eq_left (split.apply_symm_apply (xW, xV)).symm, pi_apply,
    Cslib.Probability.PMF.bind_map_prodMk_apply, pi_apply, pi_apply]
  · simp_rw [pi_apply]
    rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    congr 1
    · rw [Fintype.prod_prod_type]; rfl
    · rw [Fintype.prod_prod_type]; rfl
  · intro f hne
    rw [ite_eq_right]
    intro h; exact hne (split.injective (h.symm.trans (split.apply_symm_apply (xW, xV)).symm))

end BatchIndexing

/-! ### Graph Reconstruction, Energy Tightening, and Markov Chain Congruence -/

section Helpers

/-- Reconstruct a simple graph from a symmetric `Option EInfo` adjacency matrix. -/
def reconstructGraph {n : ℕ} {EInfo : Type}
    (eInf : Fin n → Fin n → Option EInfo) : SimpleGraph (Fin n) where
  Adj u w := u ≠ w ∧ (eInf u w).isSome ∧ (eInf w u).isSome
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

theorem reconstructGraph_eq {n : ℕ} {EInfo : Type} (G : SimpleGraph (Fin n))
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo) :
    reconstructGraph edgeInfo = G := by
  ext u w
  change (u ≠ w ∧ (edgeInfo u w).isSome ∧ (edgeInfo w u).isSome) ↔ G.Adj u w
  rw [hE.isSome_iff u w, hE.isSome_iff w u]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨G.ne_of_adj h, h, h.symm⟩⟩

/-- Replace `M.maxEnergy` by any valid upper bound `H` without changing `states`, `hamiltonian`,
`partitionFunction`, or `gibbsPMF`. -/
def tightenMaxEnergy {V 𝒜 : Type*} (M : GibbsModel V 𝒜) (H : ℕ)
    (hH : ∀ σ ∈ M.states, M.hamiltonian σ ≤ H) : GibbsModel V 𝒜 where
  states := M.states
  states_nonempty := M.states_nonempty
  hamiltonian := M.hamiltonian
  maxEnergy := H
  hamiltonian_le := hH

theorem tightenMaxEnergy_states {V 𝒜 : Type*} (M : GibbsModel V 𝒜) (H : ℕ)
    (hH : ∀ σ ∈ M.states, M.hamiltonian σ ≤ H) :
    (tightenMaxEnergy M H hH).states = M.states := by
  rfl

theorem tightenMaxEnergy_hamiltonian {V 𝒜 : Type*} (M : GibbsModel V 𝒜) (H : ℕ)
    (hH : ∀ σ ∈ M.states, M.hamiltonian σ ≤ H) (σ : V → 𝒜) :
    (tightenMaxEnergy M H hH).hamiltonian σ = M.hamiltonian σ := by
  rfl

theorem tightenMaxEnergy_maxEnergy {V 𝒜 : Type*} (M : GibbsModel V 𝒜) (H : ℕ)
    (hH : ∀ σ ∈ M.states, M.hamiltonian σ ≤ H) :
    (tightenMaxEnergy M H hH).maxEnergy = H := by
  rfl

theorem tightenMaxEnergy_partitionFunction {V 𝒜 : Type*} (M : GibbsModel V 𝒜) (H : ℕ)
    (hH : ∀ σ ∈ M.states, M.hamiltonian σ ≤ H) (β : ℝ) :
    (tightenMaxEnergy M H hH).partitionFunction β = M.partitionFunction β := by
  rw [GibbsModel.partitionFunction_eq_sum, GibbsModel.partitionFunction_eq_sum]
  rfl

theorem tightenMaxEnergy_gibbsPMF {V 𝒜 : Type*} (M : GibbsModel V 𝒜) (H : ℕ)
    (hH : ∀ σ ∈ M.states, M.hamiltonian σ ≤ H) (β : ℝ) :
    (tightenMaxEnergy M H hH).gibbsPMF β = M.gibbsPMF β := by
  ext σ
  by_cases hσ : σ ∈ M.states
  · rw [GibbsModel.gibbsPMF_apply_of_mem (tightenMaxEnergy M H hH) β hσ,
      GibbsModel.gibbsPMF_apply_of_mem M β hσ, tightenMaxEnergy_partitionFunction]
    rfl
  · rw [GibbsModel.gibbsPMF_apply_of_not_mem (tightenMaxEnergy M H hH) β hσ,
      GibbsModel.gibbsPMF_apply_of_not_mem M β hσ]

theorem localGibbs_hamiltonian_le {n h : ℕ} {EInfo VInfo 𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (S : LocalGibbsSpec n h EInfo VInfo 𝒜)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo) (σ : Fin n → 𝒜) :
    (S.model G edgeInfo hE vInfo).hamiltonian σ ≤ h * (n + n * n) := by
  rw [S.hamiltonian_eq G edgeInfo hE vInfo σ]
  have h1 : (∑ v : Fin n, S.vertexEnergy v (vInfo v) (σ v)) ≤ n * h := by
    calc
      _ ≤ ∑ _v : Fin n, h := Finset.sum_le_sum fun v _ ↦ S.vertexEnergy_le v (vInfo v) (σ v)
      _ = n * h := by simp
  have h2 :
      (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u w ↦ match edgeInfo u w with
          | some info => S.edgeEnergy u w info (σ u) (σ w)
          | none => 0,
          fun u w ↦ by
            dsimp only
            rw [hE.symm u w]
            cases edgeInfo u w with
            | none => rfl
            | some info => exact (S.edgeEnergy_symm u w info (σ u) (σ w)).symm⟩ e) ≤
        n * n * h := by
    calc
      _ ≤ ∑ _e ∈ G.edgeFinset, h := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ u w =>
            dsimp only [Sym2.lift_mk]
            cases edgeInfo u w with
            | none => exact Nat.zero_le h
            | some info => exact S.edgeEnergy_le u w info (σ u) (σ w)
      _ = G.edgeFinset.card * h := by simp
      _ ≤ (n * n) * h := by
          refine Nat.mul_le_mul_right h ?_
          have hcard : G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) :=
            Finset.card_le_univ G.edgeFinset
          have hsym2 : Fintype.card (Sym2 (Fin n)) ≤ n * n := by
            rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right]
            have hle : (n + 1) * n ≤ 2 * (n * n) := by
              cases n with
              | zero => simp
              | succ k => nlinarith
            exact Nat.div_le_of_le_mul hle
          exact hcard.trans hsym2
  have hring : n * h + n * n * h = h * (n + n * n) := by ring
  exact (Nat.add_le_add h1 h2).trans (le_of_eq hring)

/-- Two pairwise MRFs on `G` with identical vertex weights and identical edge weights on every
edge of `G` induce the exact same Distributed Metropolis-Hastings Markov chain. -/
theorem distributedMH_congr {V 𝒜 : Type*} [Fintype V] [Fintype 𝒜]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (F₁ F₂ : PairwiseMRF V 𝒜 G)
    (hb₁ : ∀ v, 0 < ∑ a : 𝒜, F₁.vertexWeight v a)
    (hb₂ : ∀ v, 0 < ∑ a : 𝒜, F₂.vertexWeight v a)
    {p : ℝ≥0} (hp : p ≤ 1)
    (hv : ∀ v a, F₁.vertexWeight v a = F₂.vertexWeight v a)
    (he : ∀ u w x y, G.Adj u w → F₁.edgeWeight u w x y = F₂.edgeWeight u w x y) :
    distributedMH F₁ hb₁ p = distributedMH F₂ hb₂ p := by
  have hstep : ∀ X : V → 𝒜, (distributedMH F₁ hb₁ p).step X = (distributedMH F₂ hb₂ p).step X := by
    intro X
    rw [distributedMH_step, distributedMH_step]
    have hopt : optProposalPMF F₁ hb₁ p = optProposalPMF F₂ hb₂ p := by
      funext v
      ext opt
      cases opt with
      | none => rw [optProposalPMF_none _ _ hp, optProposalPMF_none _ _ hp]
      | some c =>
        rw [optProposalPMF_some _ _ hp, optProposalPMF_some _ _ hp]
        simp_rw [hv]
    rw [hopt]
    congr 1
    funext σ
    congr 1
    refine congrArg pi (funext fun e ↦ ?_)
    have hemem : e.1 ∈ G.edgeFinset := e.2
    obtain ⟨u, w, heq⟩ : ∃ u w : V, e.1 = s(u, w) := by
      induction h : e.1 using Sym2.ind with
      | _ u w => exact ⟨u, w, rfl⟩
    rw [heq] at hemem ⊢
    have hadj : G.Adj u w := G.mem_edgeSet.mp (G.mem_edgeFinset.mp hemem)
    rw [PairwiseMRF.edgeAcceptProbSym2_mk, PairwiseMRF.edgeAcceptProbSym2_mk]
    have hmax : F₁.edgeMax u w = F₂.edgeMax u w := by
      rw [PairwiseMRF.edgeMax_eq_sup, PairwiseMRF.edgeMax_eq_sup]
      refine Finset.sup_congr rfl fun xy _ ↦ he u w xy.1 xy.2 hadj
    have hfac : ∀ x y, F₁.edgeFactor u w x y = F₂.edgeFactor u w x y := fun x y ↦ by
      rw [PairwiseMRF.edgeFactor_eq_div, PairwiseMRF.edgeFactor_eq_div, hmax, he u w x y hadj]
    cases σ u <;> cases σ w
    · rw [PairwiseMRF.edgeAcceptProb_none_none, PairwiseMRF.edgeAcceptProb_none_none]
    · rw [PairwiseMRF.edgeAcceptProb_none_some, PairwiseMRF.edgeAcceptProb_none_some, hfac]
    · rw [PairwiseMRF.edgeAcceptProb_some_none, PairwiseMRF.edgeAcceptProb_some_none, hfac]
    · rw [PairwiseMRF.edgeAcceptProb_some_some, PairwiseMRF.edgeAcceptProb_some_some,
        hfac, hfac, hfac]
  cases h1 : distributedMH F₁ hb₁ p
  cases h2 : distributedMH F₂ hb₂ p
  congr
  funext X
  have := hstep X
  rwa [h1, h2] at this

/-- Lift a deterministic protocol `P` over an arbitrary (possibly empty) message alphabet `Msg₁`
into `Msg₂` along a split injection `enc : Msg₁ → Msg₂` without increasing its round count. -/
noncomputable def liftInitProtocol {n : ℕ} {Input : Fin n → Type} {Msg₁ Msg₂ : Type}
    {Out : Fin n → Type} (P : CCProtocol.{0, 0, 0, 0} n Input Msg₁ Out)
    (enc : Msg₁ → Msg₂) (decOpt : Msg₂ → Option Msg₁) :
    CCProtocol.{0, 0, 0, 0} n Input Msg₂ Out :=
  @dite _ (Nonempty Msg₁) (Classical.propDecidable _)
    (fun hM ↦ P.mapMsg enc (fun m ↦ (decOpt m).getD (Classical.choice hM)))
    (fun _ ↦
      { rounds := 0
        State := P.State
        init := P.init
        send := fun k ↦ Fin.elim0 k
        step := fun k ↦ Fin.elim0 k
        out := P.out })

theorem liftInitProtocol_rounds_le {n : ℕ} {Input : Fin n → Type} {Msg₁ Msg₂ : Type}
    {Out : Fin n → Type} (P : CCProtocol.{0, 0, 0, 0} n Input Msg₁ Out)
    (enc : Msg₁ → Msg₂) (decOpt : Msg₂ → Option Msg₁) :
    (liftInitProtocol P enc decOpt).rounds ≤ P.rounds := by
  unfold liftInitProtocol
  by_cases hM : Nonempty Msg₁
  · rw [dite_eq_left hM, CCProtocol.rounds_mapMsg]
  · rw [dite_eq_right hM]
    exact Nat.zero_le _

theorem liftInitProtocol_run {n : ℕ} (hn : 1 ≤ n) {Input : Fin n → Type}
    {Msg₁ Msg₂ : Type} {Out : Fin n → Type} (P : CCProtocol.{0, 0, 0, 0} n Input Msg₁ Out)
    (enc : Msg₁ → Msg₂) (decOpt : Msg₂ → Option Msg₁)
    (hdec : ∀ m, decOpt (enc m) = some m) (inp : ∀ v, Input v) :
    (liftInitProtocol P enc decOpt).run inp = P.run inp := by
  unfold liftInitProtocol
  by_cases hM : Nonempty Msg₁
  · rw [dite_eq_left hM]
    exact P.run_mapMsg enc _ (fun m ↦ by simp [hdec m]) inp
  · rw [dite_eq_right hM]
    have hr0 : P.rounds = 0 := by
      by_contra hne
      have hpos : 0 < P.rounds := Nat.pos_of_ne_zero hne
      exact hM ⟨P.send ⟨0, hpos⟩ ⟨0, hn⟩ (P.init ⟨0, hn⟩ (inp ⟨0, hn⟩)) ⟨0, hn⟩⟩
    funext v
    rw [CCProtocol.run_eq, CCProtocol.run_eq]
    dsimp only
    have hAt : ∀ (k : ℕ) (hk : k ≤ P.rounds), k = 0 →
        P.runAt inp k hk v = P.init v (inp v) := by
      intro k hk hk0
      subst hk0
      rw [CCProtocol.runAt_zero]
    rw [hAt P.rounds le_rfl hr0, CCProtocol.runAt_zero]

end Helpers

end Papers.arxiv_2508_13083
