module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.PhaseExtraction

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Merging Bounded Periodic Runs into Adjacent Defects

This module formalizes the first half of the equibounded subsequence extraction in Theorem 3.8 of
Braides and Caragiulo (`arXiv:2503.16230v1`): rotating modulated-block decompositions so the longest
periodic run lies at the end while tracking the site shift `τ`, extracting a subsequence with
constant defect count and diverging/bounded coordinate dichotomy, and merging bounded periodic runs
into adjacent defects without changing `modulatedBlocks`.

## Main declarations

* `exists_subseq_merged_modulated_blocks`: given an equibounded spin sequence `σ m` on `ZMod (N m)`
  with `N m → ∞`, extracts a strictly monotone subsequence `φ` with constant segment count `S ≥ 1`,
  uniform defect-sum bound `D₀`, exact `modulatedBlocks` normal-form representations preserving `τ`
  and `energy`, and `counts k[idx] → ∞` in every coordinate `idx : Fin S`.

## Source correspondence

* Compiled lines 647–652 of `BraCar.tex` (`arXiv:2503.16230v1`):
  subsequence extraction to constant defect count `S` and merging bounded periodic segments into
  adjacent defects (`M_{i;N} → ∞` for every `i`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open Filter Set

/-! ### Rotated modulated-block representation preserving translation `τ` -/

private theorem list_max_idx : ∀ (L : List ℕ), L ≠ [] →
    ∃ (idx : ℕ) (hidx : idx < L.length), ∀ x ∈ L, x ≤ L[idx]'hidx
  | [], h => (h rfl).elim
  | [a], _ => ⟨0, by simp, fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; simp⟩
  | a :: b :: rest, _ => by
    obtain ⟨idx, hidx, hmax⟩ := list_max_idx (b :: rest) (by simp)
    by_cases hle : a ≤ (b :: rest)[idx]'hidx
    · refine ⟨idx + 1, by simp only [List.length_cons] at hidx ⊢; omega, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hle
      · simpa using hmax x hx
    · refine ⟨0, by simp, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact (hmax x hx).trans (by simpa using (not_le.mp hle).le)

private theorem list_sum_le_length_mul_max (L : List ℕ) (m : ℕ) (hm : ∀ x ∈ L, x ≤ m) :
    L.sum ≤ L.length * m := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hm x (List.mem_cons_self ..)
    have hxs := ih fun y hy ↦ hm y (List.mem_cons_of_mem _ hy)
    omega

private theorem list_take_add_one_eq {α : Type*} (L : List α) {i : ℕ} (hi : i < L.length) :
    L.take (i + 1) = L.take i ++ [L[i]'hi] :=
  List.take_add_one.trans (by simp [hi])

private theorem zmod_cast_eq_cast {A B C : ℕ} (hAB : A = B) (hAC : A = C) (x : ZMod A) :
    (ZMod.cast x : ZMod C) = ZMod.cast (ZMod.cast x : ZMod B) := by
  subst hAB; subst hAC; simp

private theorem zmod_cast_add_nat_eq {A B : ℕ} (hAB : A = B) (i : ZMod A) (d : ℕ) :
    (ZMod.cast (i + (d : ZMod A)) : ZMod B) = (ZMod.cast i : ZMod B) + (d : ZMod B) := by
  subst hAB; simp

private theorem stateOfBlocks_eq_cast_eq {L₁ L₂ : List ℕ} {N : ℕ} (hL : L₁ = L₂)
    (i : ZMod N) :
    stateOfBlocks L₁ (ZMod.cast i) = stateOfBlocks L₂ (ZMod.cast i) := by
  subst hL; rfl

private theorem exists_modulated_groundState_last_max_shift {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {C₁ : ℝ} :
    ∃ K₀ : ℕ,
      let D₀ := (1 + hStar) * K₀ + K₀ * 2 * hStar
      ∀ (N : ℕ), max D₀ (2 * hStar) < N →
      ∀ (σ : ZMod N → Bool), renormalizedEnergy N p J hStar σ ≤ C₁ →
        ∃ (τ : ZMod N) (defects : List (List ℕ)) (counts : List ℕ),
          defects.length = counts.length ∧ 1 ≤ defects.length ∧ defects.length ≤ K₀ + 1 ∧
          (∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
          (∀ M ∈ counts, Even M ∧ 2 ≤ M) ∧
          (defects.map List.sum).sum ≤ D₀ ∧
          ∃ (hc_pos : 0 < counts.length),
            N ≤ D₀ + (K₀ + 1) * hStar * counts[counts.length - 1]'(Nat.sub_lt hc_pos
              Nat.one_pos) ∧
          (modulatedBlocks hStar defects counts).sum = N ∧
          (∀ i : ZMod N,
            σ (i + τ) = stateOfBlocks (modulatedBlocks hStar defects counts) (ZMod.cast i)) ∧
          energy N p J σ = energy (modulatedBlocks hStar defects counts).sum p J
            (stateOfBlocks (modulatedBlocks hStar defects counts)) := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  obtain ⟨K₀, hK₀⟩ := nonoptimal_blocks_sum_le hp hJ hregime hhStar huniq C₁
  refine ⟨K₀, fun N hN_big σ hσ ↦ ?_⟩
  set D₀ := (1 + hStar) * K₀ + K₀ * 2 * hStar
  have hD₀_lt : D₀ < N := (le_max_left D₀ (2 * hStar)).trans_lt hN_big
  have h2h_lt : 2 * hStar < N := (le_max_right D₀ (2 * hStar)).trans_lt hN_big
  have hN : 0 < N := by omega
  obtain ⟨h, hm⟩ := exists_isMinimalBlockArray hN σ
  have hnonopt : (h.filter (· ≠ hStar)).sum ≤ K₀ := hK₀ N hN σ h hm hσ
  obtain ⟨hpos, hsum, hlen_case, τ₀, s₀, hrep⟩ := (isMinimalBlockArray_iff N σ h).mp hm
  have hev2 : Even h.length ∧ 2 ≤ h.length := by
    rcases hlen_case with h1 | h2
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      have haN : a = N := by simpa using hsum
      subst a
      have hne : N ≠ hStar := by omega
      have hsum_f : ([N].filter (· ≠ hStar)).sum = N := by simp [hne]
      have hK₀_le : K₀ ≤ D₀ := by dsimp only [D₀]; nlinarith
      omega
    · exact h2
  obtain ⟨τ₁, defects, periodicCounts, hlen, _, hlenK, hD, hM, hdef_sum, hB₀_sum, hrep₁, _⟩ :=
    exists_state_modulatedBlocks_representation hN hhStar ⟨1, rfl⟩ le_rfl σ τ₀ s₀ hev2.1
      hev2.2 hpos hsum hrep hnonopt hD₀_lt h2h_lt.le
  have hpc_ne : periodicCounts ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hlen
    omega
  obtain ⟨idx, hidx_c, hmax⟩ := list_max_idx periodicCounts hpc_ne
  have hidx_d : idx < defects.length := hlen ▸ hidx_c
  let r := idx + 1
  let initD := defects.drop r ++ defects.take idx
  let D_last := defects[idx]'hidx_d
  let initC := periodicCounts.drop r ++ periodicCounts.take idx
  let M_max := periodicCounts[idx]'hidx_c
  let defects' := initD ++ [D_last]
  let counts' := initC ++ [M_max]
  have htake_d : defects.take r = defects.take idx ++ [D_last] :=
    list_take_add_one_eq defects hidx_d
  have htake_c : periodicCounts.take r = periodicCounts.take idx ++ [M_max] :=
    list_take_add_one_eq periodicCounts hidx_c
  have hrot_d : defects.drop r ++ defects.take r = defects' := by
    rw [htake_d, ← List.append_assoc]
  have hrot_c : periodicCounts.drop r ++ periodicCounts.take r = counts' := by
    rw [htake_c, ← List.append_assoc]
  have hperm_d : defects'.Perm defects := by
    rw [← hrot_d]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hperm_c : counts'.Perm periodicCounts := by
    rw [← hrot_c]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hinit_len : initD.length = initC.length := by
    simp only [initD, initC, List.length_append, List.length_drop, List.length_take]
    omega
  have hlen' : defects'.length = counts'.length := by simp [defects', counts', hinit_len]
  have hlen1' : 1 ≤ defects'.length := by simp [defects']
  have hlenK' : defects'.length ≤ K₀ + 1 := by
    rw [hperm_d.length_eq]; exact hlenK
  have hD' : ∀ D ∈ defects', Even D.length ∧ ∀ b ∈ D, 0 < b := fun D hDin ↦
    hD D (hperm_d.mem_iff.mp hDin)
  have hM' : ∀ M ∈ counts', Even M ∧ 2 ≤ M := fun M hMin ↦
    hM M (hperm_c.mem_iff.mp hMin)
  have hdef_sum' : (defects'.map List.sum).sum ≤ D₀ := by
    rw [(hperm_d.map List.sum).sum_eq]
    exact hdef_sum
  let B₀ := modulatedBlocks hStar defects periodicCounts
  let B := modulatedBlocks hStar defects' counts'
  let pre := modulatedBlocks hStar (defects.take r) (periodicCounts.take r)
  let suf := modulatedBlocks hStar (defects.drop r) (periodicCounts.drop r)
  have hlen_take : (defects.take r).length = (periodicCounts.take r).length := by
    simp [List.length_take, hlen]
  have hlen_drop : (defects.drop r).length = (periodicCounts.drop r).length := by
    simp [List.length_drop, hlen]
  have hB₀_eq : B₀ = pre ++ suf := by
    dsimp only [B₀, pre, suf]
    conv_lhs => rw [← List.take_append_drop r defects, ← List.take_append_drop r periodicCounts]
    exact modulatedBlocks_append hStar hlen_take
  have hB_eq : B = suf ++ pre := by
    dsimp only [B, pre, suf]
    rw [← hrot_d, ← hrot_c]
    exact modulatedBlocks_append hStar hlen_drop
  have hB_rot : B = B₀.drop pre.length ++ B₀.take pre.length := by
    rw [hB_eq, hB₀_eq, List.drop_left' rfl, List.take_left' rfl]
  have hB₀_ev : Even B₀.length :=
    modulatedBlocks_even_length hStar (fun D hD₁ ↦ (hD D hD₁).1) (fun M hM₁ ↦ (hM M hM₁).1)
  have hB_sum_eq : B.sum = N := by
    have hs : B.sum = B₀.sum := by
      rw [hB_eq, hB₀_eq, List.sum_append, List.sum_append, Nat.add_comm]
    exact hs.trans hB₀_sum
  let τ : ZMod N := (pre.sum : ZMod N) + τ₁
  have hc_pos : 0 < counts'.length := by simp [counts']
  have hlast_eq : counts'[counts'.length - 1]'(Nat.sub_lt hc_pos Nat.one_pos) = M_max := by
    simp [counts']
  have hN_le : N ≤ D₀ + (K₀ + 1) * hStar * counts'[counts'.length - 1]'(Nat.sub_lt hc_pos
      Nat.one_pos) := by
    rw [hlast_eq]
    have hpc_sum : periodicCounts.sum ≤ periodicCounts.length * M_max :=
      list_sum_le_length_mul_max periodicCounts M_max hmax
    have hpc_len : periodicCounts.length ≤ K₀ + 1 := by omega
    have hmod_sum : B₀.sum = (defects.map List.sum).sum + periodicCounts.sum * hStar :=
      modulatedBlocks_sum hStar hlen
    have hmul1 : periodicCounts.sum * hStar ≤ (K₀ + 1) * M_max * hStar :=
      Nat.mul_le_mul_right hStar (hpc_sum.trans (Nat.mul_le_mul_right M_max hpc_len))
    have hmul2 : (K₀ + 1) * M_max * hStar = (K₀ + 1) * hStar * M_max := by ring
    calc N = B₀.sum := hB₀_sum.symm
      _ = (defects.map List.sum).sum + periodicCounts.sum * hStar := hmod_sum
      _ ≤ D₀ + (K₀ + 1) * hStar * M_max := Nat.add_le_add hdef_sum (hmul1.trans_eq hmul2)
  have hstate_B : ∀ i : ZMod N, σ (i + τ) = stateOfBlocks B (ZMod.cast i) := fun i ↦ by
    have hrot := stateOfBlocks_rotate hB₀_ev (hB₀_sum.symm ▸ hN) pre.length
      (ZMod.cast i : ZMod B₀.sum)
    have htake_eq : B₀.take pre.length = pre := by
      conv_lhs => rw [hB₀_eq]; exact List.take_left' rfl
    have hev_pre : Even pre.length := modulatedBlocks_even_length hStar
      (fun D hD₁ ↦ (hD D (List.mem_of_mem_take hD₁)).1)
      (fun M hM₁ ↦ (hM M (List.mem_of_mem_take hM₁)).1)
    have hev_dec : decide (Odd (B₀.take pre.length).length) = false := by
      rw [htake_eq]
      exact decide_eq_false (Nat.not_odd_iff_even.mpr hev_pre)
    rw [hev_dec, Bool.false_xor, htake_eq] at hrot
    have hcast1 : stateOfBlocks B (ZMod.cast i) =
        stateOfBlocks (B₀.drop pre.length ++ B₀.take pre.length) (ZMod.cast i) :=
      stateOfBlocks_eq_cast_eq hB_rot i
    have hcast2 : (ZMod.cast i : ZMod (B₀.drop pre.length ++ B₀.take pre.length).sum) =
        ZMod.cast (ZMod.cast i : ZMod B₀.sum) :=
      zmod_cast_eq_cast hB₀_sum.symm (by rw [← hB_rot]; exact hB_sum_eq.symm) i
    have hcast3 : (ZMod.cast (i + (pre.sum : ZMod N)) : ZMod B₀.sum) =
        (ZMod.cast i : ZMod B₀.sum) + (pre.sum : ZMod B₀.sum) :=
      zmod_cast_add_nat_eq hB₀_sum.symm i pre.sum
    rw [hcast1, hcast2, htake_eq, hrot, ← hcast3, ← hrep₁ (i + (pre.sum : ZMod N))]
    simp only [τ, add_assoc]
  have hE_B : energy N p J σ = energy B.sum p J (stateOfBlocks B) := by
    rw [← energy_translate N p J σ τ, funext hstate_B, energy_cast_eq hB_sum_eq.symm]
  exact ⟨τ, defects', counts', hlen', hlen1', hlenK', hD', hM', hdef_sum',
    ⟨hc_pos, hN_le, hB_sum_eq, hstate_B, hE_B⟩⟩

/-! ### Sequence dichotomy and merging bounded periodic runs into adjacent defects -/

private theorem exists_subseq_nat_tendsto_or_bdd (f : ℕ → ℕ) :
    (∃ B : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, f (φ k) ≤ B) ∨
    Tendsto f atTop atTop := by
  by_cases ht : Tendsto f atTop atTop
  · exact Or.inr ht
  · left
    rw [tendsto_atTop_atTop] at ht
    push Not at ht
    obtain ⟨B, hB⟩ := ht
    have hstep : ∀ N : ℕ, ∃ n > N, f n ≤ B := fun N ↦ by
      obtain ⟨n, hn, hfn⟩ := hB (N + 1)
      exact ⟨n, by omega, hfn.le⟩
    obtain ⟨φ, hφ, hφ_bd⟩ := Nat.exists_strictMono_subsequence hstep
    exact ⟨B, φ, hφ, hφ_bd⟩

private theorem exists_subseq_fin_dichotomy {S : ℕ} (c : ℕ → Fin S → ℕ) :
    ∀ (n : ℕ) (hn : n ≤ S),
      ∃ (φ : ℕ → ℕ) (gs : Fin n → Bool) (B : ℕ),
        StrictMono φ ∧
        ∀ i : Fin n,
          (gs i = true → Tendsto (fun k ↦ c (φ k) ⟨i.val, i.isLt.trans_le hn⟩) atTop atTop) ∧
          (gs i = false → ∀ k, c (φ k) ⟨i.val, i.isLt.trans_le hn⟩ ≤ B)
  | 0, _ => ⟨id, Fin.elim0, 0, strictMono_id, fun i ↦ i.elim0⟩
  | n + 1, hn => by
    obtain ⟨φ₀, gs₀, B₀, hφ₀, hspec₀⟩ := exists_subseq_fin_dichotomy c n (by omega)
    let f : ℕ → ℕ := fun k ↦ c (φ₀ k) ⟨n, hn⟩
    rcases exists_subseq_nat_tendsto_or_bdd f with ⟨B₁, ψ, hψ, hψ_le⟩ | ht
    · refine ⟨φ₀ ∘ ψ, fun i ↦ if hi : i.val < n then gs₀ ⟨i.val, hi⟩ else false, max B₀ B₁,
        hφ₀.comp hψ, fun i ↦ ?_⟩
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]
        have hrec := hspec₀ ⟨i.val, hi⟩
        refine ⟨fun ht' ↦ (hrec.1 ht').comp hψ.tendsto_atTop, fun hf' k ↦ ?_⟩
        exact (hrec.2 hf' (ψ k)).trans (le_max_left _ _)
      · have hin : i.val = n := by omega
        simp only [hi, ↓reduceDIte]
        refine ⟨fun htrue ↦ (Bool.false_ne_true htrue).elim, fun _ k ↦ ?_⟩
        have heq : (⟨i.val, i.isLt.trans_le hn⟩ : Fin S) = ⟨n, hn⟩ := Fin.ext hin
        dsimp only [Function.comp_def]
        rw [heq]
        exact (hψ_le k).trans (le_max_right _ _)
    · refine ⟨φ₀, fun i ↦ if hi : i.val < n then gs₀ ⟨i.val, hi⟩ else true, B₀, hφ₀,
        fun i ↦ ?_⟩
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]
        exact hspec₀ ⟨i.val, hi⟩
      · have hin : i.val = n := by omega
        simp only [hi, ↓reduceDIte]
        refine ⟨fun _ ↦ ?_, fun hfalse ↦ by simp at hfalse⟩
        have heq : (⟨i.val, i.isLt.trans_le hn⟩ : Fin S) = ⟨n, hn⟩ := Fin.ext hin
        simpa [heq] using ht

private def mergeAux (hStar : ℕ) (acc : List ℕ) :
    List (List ℕ) → List ℕ → List Bool → List (List ℕ) × List ℕ
  | D :: ds, M :: cs, g :: gs =>
    if g then
      let res := mergeAux hStar [] ds cs gs
      ((acc ++ D) :: res.1, M :: res.2)
    else
      mergeAux hStar (acc ++ D ++ List.replicate M hStar) ds cs gs
  | _, _, _ => ([], [])

private def filterByMask {α : Type*} : List α → List Bool → List α
  | a :: as, g :: gs => if g then a :: filterByMask as gs else filterByMask as gs
  | _, _ => []

private theorem mergeAux_snd_eq :
    ∀ (hStar : ℕ) (acc : List ℕ) (ds : List (List ℕ)) (cs : List ℕ) (gs : List Bool),
      ds.length = gs.length → cs.length = gs.length →
        (mergeAux hStar acc ds cs gs).2 = filterByMask cs gs
  | _, _, [], [], [], _, _ => rfl
  | _, _, [], [], _ :: _, h1, _ => by simp at h1
  | _, _, [], _ :: _, _, h1, h2 => by simp only [List.length_nil, List.length_cons] at h1 h2; omega
  | _, _, _ :: _, [], _, h1, h2 => by simp only [List.length_nil, List.length_cons] at h1 h2; omega
  | _, _, _ :: _, _ :: _, [], h1, _ => by simp at h1
  | hStar, acc, D :: ds, M :: cs, g :: gs, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    by_cases hg : g
    · subst hg
      simp [mergeAux, filterByMask, mergeAux_snd_eq hStar [] ds cs gs h1 h2]
    · simp only [Bool.not_eq_true] at hg
      subst hg
      simp [mergeAux, filterByMask, mergeAux_snd_eq hStar _ ds cs gs h1 h2]

private theorem mergeAux_fst_length :
    ∀ (hStar : ℕ) (acc : List ℕ) (ds : List (List ℕ)) (cs : List ℕ) (gs : List Bool),
      ds.length = gs.length → cs.length = gs.length →
        (mergeAux hStar acc ds cs gs).1.length = gs.count true
  | _, _, [], [], [], _, _ => rfl
  | _, _, [], [], _ :: _, h1, _ => by simp at h1
  | _, _, [], _ :: _, _, h1, h2 => by simp only [List.length_nil, List.length_cons] at h1 h2; omega
  | _, _, _ :: _, [], _, h1, h2 => by simp only [List.length_nil, List.length_cons] at h1 h2; omega
  | _, _, _ :: _, _ :: _, [], h1, _ => by simp at h1
  | hStar, acc, D :: ds, M :: cs, true :: gs, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp [mergeAux, List.count_cons_self, mergeAux_fst_length hStar [] ds cs gs h1 h2]
  | hStar, acc, D :: ds, M :: cs, false :: gs, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp [mergeAux, mergeAux_fst_length hStar _ ds cs gs h1 h2]

private theorem filterByMask_length {α : Type*} :
    ∀ (xs : List α) (gs : List Bool), xs.length = gs.length →
      (filterByMask xs gs).length = gs.count true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: xs, true :: gs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [filterByMask, List.count_cons_self, filterByMask_length xs gs h]
  | _ :: xs, false :: gs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [filterByMask, filterByMask_length xs gs h]

private theorem filterByMask_getElem_exists :
    ∀ (gs : List Bool) (k : ℕ), k < gs.count true →
      ∃ (i : ℕ) (hi : i < gs.length), gs[i]'hi = true ∧
        ∀ (cs : List ℕ) (hcs : cs.length = gs.length)
          (hkc : k < (filterByMask cs gs).length),
          (filterByMask cs gs)[k]'hkc = cs[i]'(hcs ▸ hi)
  | [], _, hk => by simp at hk
  | true :: gs, 0, _ => by
    refine ⟨0, by simp, rfl, fun cs hcs hkc ↦ ?_⟩
    cases cs with
    | nil => simp at hcs
    | cons c cs' => simp [filterByMask]
  | true :: gs, k + 1, hk => by
    simp only [List.count_cons_self] at hk
    obtain ⟨i, hi, hgi, hspec⟩ := filterByMask_getElem_exists gs k (by omega)
    refine ⟨i + 1, by simp only [List.length_cons]; omega, by simpa using hgi,
      fun cs hcs hkc ↦ ?_⟩
    cases cs with
    | nil => simp at hcs
    | cons c cs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hcs
      simp only [filterByMask, ↓reduceIte, List.getElem_cons_succ]
      exact hspec cs' hcs _
  | false :: gs, k, hk => by
    simp only [List.count_cons] at hk
    have hk' : k < gs.count true := by simpa using hk
    obtain ⟨i, hi, hgi, hspec⟩ := filterByMask_getElem_exists gs k hk'
    refine ⟨i + 1, by simp only [List.length_cons]; omega, by simpa using hgi,
      fun cs hcs hkc ↦ ?_⟩
    cases cs with
    | nil => simp at hcs
    | cons c cs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hcs
      simp only [filterByMask, Bool.false_eq_true, ↓reduceIte]
      exact hspec cs' hcs _

private theorem mergeAux_modulatedBlocks :
    ∀ (hStar : ℕ) (acc : List ℕ) (ds : List (List ℕ)) (cs : List ℕ) (gs : List Bool),
      ds.length = gs.length → cs.length = gs.length → gs.getLast? = some true →
        modulatedBlocks hStar (mergeAux hStar acc ds cs gs).1 (mergeAux hStar acc ds cs gs).2 =
          acc ++ modulatedBlocks hStar ds cs
  | _, _, _, _, [], _, _, hlast => by simp at hlast
  | _, _, [], _, _ :: _, h1, _, _ => by simp at h1
  | _, _, _, [], _ :: _, _, h2, _ => by simp at h2
  | hStar, acc, D :: ds, M :: cs, true :: gs, h1, h2, hlast => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    cases gs with
    | nil =>
      have hds : ds = [] := List.length_eq_zero_iff.mp h1
      have hcs : cs = [] := List.length_eq_zero_iff.mp h2
      subst hds; subst hcs
      simp [mergeAux, modulatedBlocks_cons, List.append_assoc]
    | cons g' gs' =>
      have hlast' : (g' :: gs').getLast? = some true := by
        simpa [List.getLast?_cons_cons] using hlast
      have ih := mergeAux_modulatedBlocks hStar [] ds cs (g' :: gs') h1 h2 hlast'
      simp only [mergeAux, ↓reduceIte, modulatedBlocks_cons, ih, List.nil_append,
        List.append_assoc]
  | hStar, acc, D :: ds, M :: cs, false :: gs, h1, h2, hlast => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    cases gs with
    | nil => simp at hlast
    | cons g' gs' =>
      have hlast' : (g' :: gs').getLast? = some true := by
        simpa [List.getLast?_cons_cons] using hlast
      have ih := mergeAux_modulatedBlocks hStar (acc ++ D ++ List.replicate M hStar) ds cs
        (g' :: gs') h1 h2 hlast'
      simp only [mergeAux, Bool.false_eq_true, ↓reduceIte]
      rw [ih, modulatedBlocks_cons, List.append_assoc, List.append_assoc, List.append_assoc]

private theorem even_list_replicate {α : Type*} {n : ℕ} (hn : Even n) (x : α) :
    Even (List.replicate n x).length := by
  simpa using hn

private theorem mergeAux_defects_props :
    ∀ (hStar : ℕ), 0 < hStar → ∀ (acc : List ℕ), (Even acc.length ∧ ∀ b ∈ acc, 0 < b) →
      ∀ (ds : List (List ℕ)) (cs : List ℕ) (gs : List Bool),
      ds.length = gs.length → cs.length = gs.length →
      (∀ D ∈ ds, Even D.length ∧ ∀ b ∈ D, 0 < b) →
      (∀ M ∈ cs, Even M ∧ 2 ≤ M) →
      ∀ D ∈ (mergeAux hStar acc ds cs gs).1, Even D.length ∧ ∀ b ∈ D, 0 < b
  | _, _, _, _, [], [], [], _, _, _, _, D, hD => by simp [mergeAux] at hD
  | _, _, _, _, [], [], _ :: _, h1, _, _, _, _, _ => by simp at h1
  | _, _, _, _, [], _ :: _, _, h1, h2, _, _, _, _ => by
    simp only [List.length_nil, List.length_cons] at h1 h2; omega
  | _, _, _, _, _ :: _, [], _, h1, h2, _, _, _, _ => by
    simp only [List.length_nil, List.length_cons] at h1 h2; omega
  | _, _, _, _, _ :: _, _ :: _, [], h1, _, _, _, _, _ => by simp at h1
  | hStar, hhStar, acc, hacc, D :: ds, M :: cs, true :: gs, h1, h2, hds, hcs, D', hDin => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [mergeAux, ↓reduceIte, List.mem_cons] at hDin
    have hD0 := hds D (List.mem_cons_self ..)
    rcases hDin with rfl | hDin'
    · refine ⟨by rw [List.length_append]; exact hacc.1.add hD0.1, fun b hb ↦ ?_⟩
      rcases List.mem_append.mp hb with hb1 | hb2
      · exact hacc.2 b hb1
      · exact hD0.2 b hb2
    · exact mergeAux_defects_props hStar hhStar [] ⟨⟨0, rfl⟩, fun _ hb ↦ by simp at hb⟩ ds cs gs
        h1 h2 (fun X hX ↦ hds X (List.mem_cons_of_mem _ hX))
        (fun N hN ↦ hcs N (List.mem_cons_of_mem _ hN)) D' hDin'
  | hStar, hhStar, acc, hacc, D :: ds, M :: cs, false :: gs, h1, h2, hds, hcs, D', hDin => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [mergeAux, Bool.false_eq_true, ↓reduceIte] at hDin
    have hD0 := hds D (List.mem_cons_self ..)
    have hM0 := hcs M (List.mem_cons_self ..)
    refine mergeAux_defects_props hStar hhStar (acc ++ D ++ List.replicate M hStar)
      ⟨?_, ?_⟩ ds cs gs h1 h2 (fun X hX ↦ hds X (List.mem_cons_of_mem _ hX))
      (fun N hN ↦ hcs N (List.mem_cons_of_mem _ hN)) D' hDin
    · rw [List.length_append, List.length_append]
      exact (hacc.1.add hD0.1).add (even_list_replicate hM0.1 hStar)
    · intro b hb
      rcases List.mem_append.mp hb with hb12 | hb3
      · rcases List.mem_append.mp hb12 with hb1 | hb2
        · exact hacc.2 b hb1
        · exact hD0.2 b hb2
      · rw [List.mem_replicate] at hb3
        exact hb3.2 ▸ hhStar

private theorem mergeAux_counts_props (hStar : ℕ) (acc : List ℕ) (ds : List (List ℕ))
    (cs : List ℕ) (gs : List Bool) (h1 : ds.length = gs.length) (h2 : cs.length = gs.length)
    (hcs : ∀ M ∈ cs, Even M ∧ 2 ≤ M) :
    ∀ M ∈ (mergeAux hStar acc ds cs gs).2, Even M ∧ 2 ≤ M := by
  rw [mergeAux_snd_eq hStar acc ds cs gs h1 h2]
  intro M hM
  have hmem : M ∈ cs := by
    clear h1 h2 hcs
    induction cs generalizing gs with
    | nil => cases gs <;> simp [filterByMask] at hM
    | cons c cs' ih =>
      cases gs with
      | nil => simp [filterByMask] at hM
      | cons g gs' =>
        simp only [filterByMask] at hM
        split_ifs at hM
        · rcases List.mem_cons.mp hM with rfl | hM'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih gs' hM')
        · exact List.mem_cons_of_mem _ (ih gs' hM)
  exact hcs M hmem

private theorem mergeAux_sum_le :
    ∀ (hStar : ℕ) (acc : List ℕ) (ds : List (List ℕ)) (cs : List ℕ) (gs : List Bool) (B : ℕ),
      ds.length = gs.length → ∀ (h2 : cs.length = gs.length),
      (∀ (i : ℕ) (hi : i < gs.length), gs[i]'hi = false → cs[i]'(h2 ▸ hi) ≤ B) →
        ((mergeAux hStar acc ds cs gs).1.map List.sum).sum ≤
          acc.sum + (ds.map List.sum).sum + gs.length * B * hStar
  | _, _, [], [], [], _, _, _, _ => by simp [mergeAux]
  | _, _, [], [], _ :: _, _, h1, _, _ => by simp at h1
  | _, _, [], _ :: _, _, _, h1, h2, _ => by
    simp only [List.length_nil, List.length_cons] at h1 h2; omega
  | _, _, _ :: _, [], _, _, h1, h2, _ => by
    simp only [List.length_nil, List.length_cons] at h1 h2; omega
  | _, _, _ :: _, _ :: _, [], _, h1, _, _ => by simp at h1
  | hStar, acc, D :: ds, M :: cs, true :: gs, B, h1, h2, hbd => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    have hbd' : ∀ (i : ℕ) (hi : i < gs.length), gs[i]'hi = false → cs[i]'(h2 ▸ hi) ≤ B :=
      fun i hi hgi ↦ hbd (i + 1) (Nat.succ_lt_succ hi) (by simpa using hgi)
    have ih := mergeAux_sum_le hStar [] ds cs gs B h1 h2 hbd'
    simp only [mergeAux, ↓reduceIte, List.map_cons, List.sum_cons, List.sum_append,
      List.sum_nil, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega
  | hStar, acc, D :: ds, M :: cs, false :: gs, B, h1, h2, hbd => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    have hM_le : M ≤ B := hbd 0 (by simp) rfl
    have hbd' : ∀ (i : ℕ) (hi : i < gs.length), gs[i]'hi = false → cs[i]'(h2 ▸ hi) ≤ B :=
      fun i hi hgi ↦ hbd (i + 1) (Nat.succ_lt_succ hi) (by simpa using hgi)
    have ih := mergeAux_sum_le hStar (acc ++ D ++ List.replicate M hStar) ds cs gs B h1 h2 hbd'
    simp only [mergeAux, Bool.false_eq_true, ↓reduceIte, List.sum_append, List.sum_replicate,
      smul_eq_mul, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    have hmul : M * hStar ≤ B * hStar := Nat.mul_le_mul_right hStar hM_le
    omega

/-! ### Merged subsequence extraction -/

/-- Merged modulated-block subsequence extraction: given an equibounded spin sequence `σ m` on
`ZMod (N m)` with `N m → ∞`, extracts a strictly monotone subsequence `φ` with constant segment
count `S ≥ 1`, uniform defect-sum bound `D₀`, rotated and merged `modulatedBlocks` presentations
`(τ, defects, counts)` preserving `energy`, and `counts k[idx] → ∞` in every coordinate. -/
theorem exists_subseq_merged_modulated_blocks {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop)
    (σ : ∀ m, ZMod (N m) → Bool) {C₁ : ℝ}
    (hE_bd : ∀ m, renormalizedEnergy (N m) p J hStar (σ m) ≤ C₁) :
    ∃ (φ : ℕ → ℕ) (S : ℕ) (D₀ : ℕ)
      (τ : ∀ k, ZMod (N (φ k))) (defects : ℕ → List (List ℕ)) (counts : ℕ → List ℕ),
      0 < S ∧ StrictMono φ ∧
      (∀ k, (defects k).length = S ∧ (counts k).length = S) ∧
      (∀ k, ∀ D ∈ defects k, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
      (∀ k, ∀ M ∈ counts k, Even M ∧ 2 ≤ M) ∧
      (∀ k, ((defects k).map List.sum).sum ≤ D₀) ∧
      (∀ k, (modulatedBlocks hStar (defects k) (counts k)).sum = N (φ k)) ∧
      (∀ k (i : ZMod (N (φ k))),
        σ (φ k) (i + τ k) =
          stateOfBlocks (modulatedBlocks hStar (defects k) (counts k)) (ZMod.cast i)) ∧
      (∀ k, energy (N (φ k)) p J (σ (φ k)) =
        energy (modulatedBlocks hStar (defects k) (counts k)).sum p J
          (stateOfBlocks (modulatedBlocks hStar (defects k) (counts k)))) ∧
      (∀ idx : Fin S,
        Tendsto (fun k ↦ (counts k)[idx.val]?.elim 0 id) atTop atTop) := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  obtain ⟨K₀, hK₀⟩ := exists_modulated_groundState_last_max_shift hp hJ hregime huniq (C₁ := C₁)
  set D₀ := (1 + hStar) * K₀ + K₀ * 2 * hStar
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hN_top.eventually_gt_atTop (max D₀ (2 * hStar)))
  have hraw : ∀ m : ℕ, ∃ (τ : ZMod (N (m + m₀))) (defects : List (List ℕ)) (counts : List ℕ),
      defects.length = counts.length ∧ 1 ≤ defects.length ∧ defects.length ≤ K₀ + 1 ∧
      (∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
      (∀ M ∈ counts, Even M ∧ 2 ≤ M) ∧
      (defects.map List.sum).sum ≤ D₀ ∧
      ∃ (hc_pos : 0 < counts.length),
        N (m + m₀) ≤ D₀ + (K₀ + 1) * hStar * counts[counts.length - 1]'(Nat.sub_lt hc_pos
          Nat.one_pos) ∧
      (modulatedBlocks hStar defects counts).sum = N (m + m₀) ∧
      (∀ i : ZMod (N (m + m₀)),
        σ (m + m₀) (i + τ) = stateOfBlocks (modulatedBlocks hStar defects counts) (ZMod.cast i)) ∧
      energy (N (m + m₀)) p J (σ (m + m₀)) = energy (modulatedBlocks hStar defects counts).sum p J
        (stateOfBlocks (modulatedBlocks hStar defects counts)) :=
    fun m ↦ hK₀ (N (m + m₀)) (hm₀ (m + m₀) (Nat.le_add_left m₀ m)) (σ (m + m₀)) (hE_bd (m + m₀))
  choose τ₀ defs₀ cnts₀ hraw_len hraw_1 hraw_K hraw_D hraw_M hraw_sum hraw_c hraw_N hraw_B
    hraw_rep hraw_E using hraw
  let lenFn : ℕ → Fin (K₀ + 2) := fun m ↦ ⟨(defs₀ m).length, by have := hraw_K m; omega⟩
  obtain ⟨S_fin, hinf_S⟩ := Finite.exists_infinite_fiber lenFn
  obtain ⟨φ₁, hφ₁, hφ₁_len⟩ := Nat.exists_strictMono_subsequence fun B ↦ by
    obtain ⟨m, hm_mem, hm_gt⟩ := (Set.infinite_coe_iff.mp hinf_S).exists_gt B
    exact ⟨m, hm_gt, hm_mem⟩
  let S : ℕ := S_fin.val
  have hS_pos : 0 < S := by
    have h1 := hraw_1 (φ₁ 0)
    have heq : lenFn (φ₁ 0) = S_fin := hφ₁_len 0
    have heq' : (defs₀ (φ₁ 0)).length = S := congrArg Fin.val heq
    omega
  have hS_len : ∀ k, (defs₀ (φ₁ k)).length = S ∧ (cnts₀ (φ₁ k)).length = S := fun k ↦ by
    have h1 : (defs₀ (φ₁ k)).length = S := congrArg Fin.val (hφ₁_len k)
    exact ⟨h1, (hraw_len (φ₁ k)).symm.trans h1⟩
  let c_fn : ℕ → Fin S → ℕ := fun k i ↦
    (cnts₀ (φ₁ k))[i.val]'(by rw [(hS_len k).2]; exact i.isLt)
  obtain ⟨φ₂, gs_fin, B_bd, hφ₂, hspec⟩ := exists_subseq_fin_dichotomy c_fn S le_rfl
  let last_i : Fin S := ⟨S - 1, Nat.sub_lt hS_pos Nat.one_pos⟩
  have hlast_true : gs_fin last_i = true := by
    by_contra hnot
    simp only [Bool.not_eq_true] at hnot
    have hbd_last := (hspec last_i).2 hnot
    have hN_le_bd : ∀ k : ℕ, N (φ₁ (φ₂ k) + m₀) ≤ D₀ + (K₀ + 1) * hStar * B_bd := fun k ↦ by
      have h1 := hraw_N (φ₁ (φ₂ k))
      have hlen_c : (cnts₀ (φ₁ (φ₂ k))).length = S := (hS_len (φ₂ k)).2
      have hc_eq : (cnts₀ (φ₁ (φ₂ k)))[(cnts₀ (φ₁ (φ₂ k))).length - 1]'(Nat.sub_lt
          (hraw_c _) Nat.one_pos) = c_fn (φ₂ k) last_i := by
        dsimp only [c_fn, last_i]
        congr 1
        omega
      rw [hc_eq] at h1
      have hc_le : c_fn (φ₂ k) last_i ≤ B_bd := hbd_last k
      have hmul : (K₀ + 1) * hStar * c_fn (φ₂ k) last_i ≤ (K₀ + 1) * hStar * B_bd :=
        Nat.mul_le_mul_left _ hc_le
      omega
    have hN_sub_top : Tendsto (fun k ↦ N (φ₁ (φ₂ k) + m₀)) atTop atTop := by
      refine hN_top.comp (tendsto_atTop.mpr fun b ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp (hφ₁.comp hφ₂).tendsto_atTop b)
      exact eventually_atTop.mpr ⟨N₀, fun k hk ↦ (hN₀ k hk).trans (Nat.le_add_right _ m₀)⟩
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      (hN_sub_top.eventually_gt_atTop (D₀ + (K₀ + 1) * hStar * B_bd))
    have := hN_le_bd k
    have := hk k le_rfl
    omega
  let gs : List Bool := List.ofFn gs_fin
  have hgs_len : gs.length = S := List.length_ofFn
  have hgs_ne : gs ≠ [] := by
    intro h0
    have h0l := congrArg List.length h0
    rw [hgs_len, List.length_nil] at h0l
    omega
  have hgs_last : gs.getLast? = some true := by
    rw [List.getLast?_eq_some_getLast hgs_ne, List.getLast_eq_getElem]
    have hidx_lt : gs.length - 1 < gs.length := Nat.sub_lt (by omega) Nat.one_pos
    have hget : gs[gs.length - 1]'hidx_lt = gs_fin last_i := by
      simp [gs, hgs_len, last_i]
    rw [hget, hlast_true]
  have htrue_mem : true ∈ gs := List.mem_of_getLast? hgs_last
  let S' : ℕ := gs.count true
  have hS'_pos : 0 < S' := List.count_pos_iff.mpr htrue_mem
  let φ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k) + m₀
  let τ : ∀ k, ZMod (N (φ k)) := fun k ↦ τ₀ (φ₁ (φ₂ k))
  let defects : ℕ → List (List ℕ) :=
    fun k ↦ (mergeAux hStar [] (defs₀ (φ₁ (φ₂ k))) (cnts₀ (φ₁ (φ₂ k))) gs).1
  let counts : ℕ → List ℕ :=
    fun k ↦ (mergeAux hStar [] (defs₀ (φ₁ (φ₂ k))) (cnts₀ (φ₁ (φ₂ k))) gs).2
  let D₀' : ℕ := D₀ + S * B_bd * hStar
  have hφ_strict : StrictMono φ :=
    fun a b hab ↦ Nat.add_lt_add_right (hφ₁ (hφ₂ hab)) m₀
  refine ⟨φ, S', D₀', τ, defects, counts, hS'_pos, hφ_strict, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have h1 : (defs₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).1).trans hgs_len.symm
    have h2 : (cnts₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).2).trans hgs_len.symm
    refine ⟨mergeAux_fst_length hStar [] _ _ gs h1 h2, ?_⟩
    dsimp only [counts]
    rw [mergeAux_snd_eq hStar [] _ _ gs h1 h2]
    exact filterByMask_length _ gs h2
  · intro k D hDk
    have h1 : (defs₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).1).trans hgs_len.symm
    have h2 : (cnts₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).2).trans hgs_len.symm
    exact mergeAux_defects_props hStar hhStar [] ⟨⟨0, rfl⟩, fun _ h ↦ by simp at h⟩ _ _ gs
      h1 h2 (hraw_D _) (hraw_M _) D hDk
  · intro k M hMk
    have h1 : (defs₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).1).trans hgs_len.symm
    have h2 : (cnts₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).2).trans hgs_len.symm
    exact mergeAux_counts_props hStar [] _ _ gs h1 h2 (hraw_M _) M hMk
  · intro k
    have h1 : (defs₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).1).trans hgs_len.symm
    have h2 : (cnts₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).2).trans hgs_len.symm
    have hbd_mask : ∀ (i : ℕ) (hi : i < gs.length), gs[i]'hi = false →
        (cnts₀ (φ₁ (φ₂ k)))[i]'(h2 ▸ hi) ≤ B_bd := fun i hi hgi ↦ by
      have hiS : i < S := hgs_len ▸ hi
      have hgs_eq : gs[i]'hi = gs_fin ⟨i, hiS⟩ := by simp [gs]
      have hfin_f : gs_fin ⟨i, hiS⟩ = false := hgs_eq.symm.trans hgi
      exact (hspec ⟨i, hiS⟩).2 hfin_f k
    have hle := mergeAux_sum_le hStar [] (defs₀ (φ₁ (φ₂ k))) (cnts₀ (φ₁ (φ₂ k))) gs B_bd
      h1 h2 hbd_mask
    simp only [List.sum_nil, zero_add] at hle
    have hsum_raw := hraw_sum (φ₁ (φ₂ k))
    rw [hgs_len] at hle
    exact hle.trans (by omega)
  · intro k
    have h1 : (defs₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).1).trans hgs_len.symm
    have h2 : (cnts₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).2).trans hgs_len.symm
    rw [mergeAux_modulatedBlocks hStar [] _ _ gs h1 h2 hgs_last, List.nil_append]
    exact hraw_B (φ₁ (φ₂ k))
  · intro k i
    have h1 : (defs₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).1).trans hgs_len.symm
    have h2 : (cnts₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).2).trans hgs_len.symm
    have hmod_eq := mergeAux_modulatedBlocks hStar [] (defs₀ (φ₁ (φ₂ k))) (cnts₀ (φ₁ (φ₂ k))) gs
      h1 h2 hgs_last
    rw [List.nil_append] at hmod_eq
    have hcast_eq := stateOfBlocks_eq_cast_eq hmod_eq i
    exact (hraw_rep (φ₁ (φ₂ k)) i).trans hcast_eq.symm
  · intro k
    have h1 : (defs₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).1).trans hgs_len.symm
    have h2 : (cnts₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).2).trans hgs_len.symm
    have hmod_eq := mergeAux_modulatedBlocks hStar [] (defs₀ (φ₁ (φ₂ k))) (cnts₀ (φ₁ (φ₂ k))) gs
      h1 h2 hgs_last
    rw [List.nil_append] at hmod_eq
    change energy (N (φ₁ (φ₂ k) + m₀)) p J (σ (φ₁ (φ₂ k) + m₀)) = _
    rw [hmod_eq]
    exact hraw_E (φ₁ (φ₂ k))
  · intro idx
    obtain ⟨i, hi, hgi, hget⟩ := filterByMask_getElem_exists gs idx.val idx.isLt
    have hiS : i < S := hgs_len ▸ hi
    have hfin_t : gs_fin ⟨i, hiS⟩ = true := by simpa [gs] using hgi
    have htend := (hspec ⟨i, hiS⟩).1 hfin_t
    refine htend.congr fun k ↦ ?_
    have h1 : (defs₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).1).trans hgs_len.symm
    have h2 : (cnts₀ (φ₁ (φ₂ k))).length = gs.length := ((hS_len (φ₂ k)).2).trans hgs_len.symm
    have hlen_f : idx.val < (filterByMask (cnts₀ (φ₁ (φ₂ k))) gs).length := by
      rw [filterByMask_length _ gs h2]; exact idx.isLt
    have hsnd : counts k = filterByMask (cnts₀ (φ₁ (φ₂ k))) gs :=
      mergeAux_snd_eq hStar [] _ _ gs h1 h2
    have hlen_c : idx.val < (counts k).length := hsnd ▸ hlen_f
    rw [List.getElem?_eq_getElem hlen_c, Option.elim_some, id_eq]
    dsimp only [c_fn]
    simp_rw [hsnd]
    exact (hget (cnts₀ (φ₁ (φ₂ k))) h2 hlen_f).symm

end Papers.arxiv_2503_16230

end

