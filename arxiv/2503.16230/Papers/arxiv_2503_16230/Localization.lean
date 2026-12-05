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

public import Papers.arxiv_2503_16230.GroundStates
public import Papers.arxiv_2503_16230.BlockDecomposition
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Anti-Phase Energy Density and Single-Defect Localization

This module formalizes Definition 3.6 (the anti-phase energy density `φ(j)` on `ZMod (2 * h*)`)
and Remark 3.7 (`\label{rmk:limitfuncmin}`, items (i)–(iii)) of Braides and Caragiulo
(`arXiv:2503.16230v1`), together with single-defect upper-bound and liminf lower-bound estimates
for the `Γ`-convergence theorem.

## Main declarations

* `modRep`, `minRenormEnergyMod`: canonical positive representative in `{1, ..., 2 * h*}` for
  classes in `ZMod (2 * h*)` and the modular minimum renormalized energy sequence.
* `antiPhaseDensity`: anti-phase energy density `φ(j)` defined via `⨆ n, sInf (· '' Ici n)`.
* `tendsto_minRenormEnergyMod`, `tendsto_minRenormalizedEnergy_of_modEq`: Remark 3.7(i) existence
  of the limit defining `φ(j)` along any sequence `N m → ∞` with `(N m : ZMod (2 * h*)) = j`.
* `antiPhaseDensity_zero`, `antiPhaseDensity_pos`, `antiPhaseDensity_nonneg`: Remark 3.7(ii)
  vanishing at `0` and uniform strict positivity for `j ≠ 0`.
* `antiPhaseDensity_add_le`, `antiPhaseDensity_sum_le`: Remark 3.7(iii) subadditivity of `φ`.
* `exists_defect_renormalizedEnergy_le`, `antiPhaseDensity_le_liminf_singleDefect`: single-defect
  recovery approximation and `EReal` liminf lower bound.

## Source correspondence

* Compiled lines 599–636 of `BraCar.tex` (`arXiv:2503.16230v1`):
  Definition 3.6 (anti-phase energy density `φ(j)`) and Remark 3.7 (`\label{rmk:limitfuncmin}`,
  items (i), (ii), (iii)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open Filter Set

/-! ### Canonical modular representatives and modular minimum renormalized energy -/

/-- Canonical positive representative in `{1, ..., 2 * hStar}` for a residue class in
`ZMod (2 * hStar)`. -/
def modRep (hStar : ℕ) (j : ZMod (2 * hStar)) : ℕ :=
  if j.val = 0 then 2 * hStar else j.val

/-- Unfolding lemma for `modRep`. -/
theorem modRep_def (hStar : ℕ) (j : ZMod (2 * hStar)) :
    modRep hStar j = if j.val = 0 then 2 * hStar else j.val := by
  rfl

/-- Canonical representative of `0` in `ZMod (2 * hStar)` is `2 * hStar`. -/
@[simp] theorem modRep_zero (hStar : ℕ) : modRep hStar 0 = 2 * hStar := by
  simp [modRep_def]

/-- Positivity of `modRep hStar j`. -/
theorem modRep_pos (hStar : ℕ) [NeZero hStar] (j : ZMod (2 * hStar)) :
    0 < modRep hStar j := by
  have hh : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  rw [modRep_def]
  split_ifs with h0
  · omega
  · exact Nat.pos_of_ne_zero h0

/-- Upper bound `modRep hStar j ≤ 2 * hStar`. -/
theorem modRep_le (hStar : ℕ) [NeZero hStar] (j : ZMod (2 * hStar)) :
    modRep hStar j ≤ 2 * hStar := by
  have hh : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have : NeZero (2 * hStar) := ⟨by omega⟩
  rw [modRep_def]
  split_ifs
  · exact le_rfl
  · exact (ZMod.val_lt j).le

/-- Strict upper bound `modRep hStar j < 2 * hStar` whenever `j ≠ 0`. -/
theorem modRep_lt_of_ne_zero {hStar : ℕ} [NeZero hStar] {j : ZMod (2 * hStar)} (hj : j ≠ 0) :
    modRep hStar j < 2 * hStar := by
  have hh : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have : NeZero (2 * hStar) := ⟨by omega⟩
  have hval : j.val ≠ 0 := mt (ZMod.val_eq_zero j).mp hj
  rw [modRep_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hval h)]
  exact ZMod.val_lt j

/-- Casting `modRep hStar j` back into `ZMod (2 * hStar)` recovers `j`. -/
@[simp] theorem modRep_cast (hStar : ℕ) [NeZero hStar] (j : ZMod (2 * hStar)) :
    (modRep hStar j : ZMod (2 * hStar)) = j := by
  have hh : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have : NeZero (2 * hStar) := ⟨by omega⟩
  rw [modRep_def]
  split_ifs with h0
  · rw [ZMod.natCast_self, (ZMod.val_eq_zero j).mp h0]
  · exact ZMod.natCast_zmod_val j

/-- Minimum renormalized energy along the congruence sequence `2 * K * hStar + modRep hStar j`. -/
noncomputable def minRenormEnergyMod (p J : ℝ) (hStar : ℕ) (j : ZMod (2 * hStar))
    (K : ℕ) : ℝ :=
  minRenormalizedEnergy (2 * K * hStar + modRep hStar j) p J hStar

/-- Unapplied unfolding lemma for `minRenormEnergyMod`. -/
theorem minRenormEnergyMod_def (p J : ℝ) (hStar : ℕ) (j : ZMod (2 * hStar)) :
    minRenormEnergyMod p J hStar j =
      fun K ↦ minRenormalizedEnergy (2 * K * hStar + modRep hStar j) p J hStar := by
  rfl

/-- Applied unfolding lemma for `minRenormEnergyMod`. -/
@[simp] theorem minRenormEnergyMod_apply (p J : ℝ) (hStar : ℕ) (j : ZMod (2 * hStar))
    (K : ℕ) :
    minRenormEnergyMod p J hStar j K =
      minRenormalizedEnergy (2 * K * hStar + modRep hStar j) p J hStar := by
  rfl

/-! ### Anti-phase energy density and Remark 3.7(i) -/

/-- Anti-phase energy density `φ(j)` on `ZMod (2 * hStar)` defined as the liminf of
`minRenormEnergyMod p J hStar j`. -/
noncomputable def antiPhaseDensity (p J : ℝ) (hStar : ℕ) (j : ZMod (2 * hStar)) : ℝ :=
  ⨆ n : ℕ, sInf (minRenormEnergyMod p J hStar j '' Set.Ici n)

/-- Unapplied unfolding lemma for `antiPhaseDensity`. -/
theorem antiPhaseDensity_def (p J : ℝ) (hStar : ℕ) :
    antiPhaseDensity p J hStar =
      fun j ↦ ⨆ n : ℕ, sInf (minRenormEnergyMod p J hStar j '' Set.Ici n) := by
  rfl

/-- Applied unfolding lemma for `antiPhaseDensity`. -/
theorem antiPhaseDensity_apply (p J : ℝ) (hStar : ℕ) (j : ZMod (2 * hStar)) :
    antiPhaseDensity p J hStar j =
      ⨆ n : ℕ, sInf (minRenormEnergyMod p J hStar j '' Set.Ici n) := by
  rfl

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

private theorem exists_modulated_groundState_last_max {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {C₁ : ℝ} :
    ∃ K₀ : ℕ,
      let D₀ := (1 + hStar) * K₀ + K₀ * 2 * hStar
      ∀ (N : ℕ), max D₀ (2 * hStar) < N →
      ∀ (σ : ZMod N → Bool), renormalizedEnergy N p J hStar σ ≤ C₁ →
        ∃ (initD : List (List ℕ)) (initC : List ℕ) (D_last : List ℕ) (M_max : ℕ),
          initD.length = initC.length ∧
          (∀ D ∈ D_last :: initD, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
          (∀ M ∈ initC, Even M ∧ 2 ≤ M) ∧
          Even M_max ∧ 2 ≤ M_max ∧
          (initD.map List.sum).sum + D_last.sum ≤ D₀ ∧
          N ≤ D₀ + (K₀ + 1) * hStar * M_max ∧
          let B := modulatedBlocks hStar (initD ++ [D_last]) (initC ++ [M_max])
          B.sum = N ∧
          renormalizedEnergy B.sum p J hStar (stateOfBlocks B) =
            renormalizedEnergy N p J hStar σ := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  obtain ⟨K₀, hK₀⟩ := nonoptimal_blocks_sum_le hp hJ hregime hhStar huniq C₁
  refine ⟨K₀, fun N hN_big σ hσ ↦ ?_⟩
  dsimp only at hN_big ⊢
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
      have hK₀_le : K₀ ≤ D₀ := by
        dsimp only [D₀]
        nlinarith
      omega
    · exact h2
  obtain ⟨τ, defects, periodicCounts, hlen, hlen1, hlenK, hD, hM, hdef_sum, hB_sum, _, hE⟩ :=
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
  have htake_d : defects.take r = defects.take idx ++ [D_last] :=
    list_take_add_one_eq defects hidx_d
  have htake_c : periodicCounts.take r = periodicCounts.take idx ++ [M_max] :=
    list_take_add_one_eq periodicCounts hidx_c
  have hrot_d : defects.drop r ++ defects.take r = initD ++ [D_last] := by
    rw [htake_d, List.append_assoc]
  have hrot_c : periodicCounts.drop r ++ periodicCounts.take r = initC ++ [M_max] := by
    rw [htake_c, List.append_assoc]
  have hperm_d : (initD ++ [D_last]).Perm defects := by
    rw [← hrot_d]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hperm_c : (initC ++ [M_max]).Perm periodicCounts := by
    rw [← hrot_c]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hinit_len : initD.length = initC.length := by
    simp only [initD, initC, List.length_append, List.length_drop, List.length_take]
    omega
  refine ⟨initD, initC, D_last, M_max, hinit_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hDin
    have hDmem : D ∈ defects := hperm_d.mem_iff.mp (by
      rcases List.mem_cons.mp hDin with rfl | hDin'
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ hDin')
    exact hD D hDmem
  · intro M hMin
    have hMmem : M ∈ periodicCounts := hperm_c.mem_iff.mp (List.mem_append_left _ hMin)
    exact hM M hMmem
  · exact (hM M_max (List.getElem_mem hidx_c)).1
  · exact (hM M_max (List.getElem_mem hidx_c)).2
  · have hsum_perm : ((initD ++ [D_last]).map List.sum).sum = (defects.map List.sum).sum :=
      (hperm_d.map List.sum).sum_eq
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero] at hsum_perm
    exact hsum_perm.trans_le hdef_sum
  · have hpc_sum : periodicCounts.sum ≤ periodicCounts.length * M_max :=
      list_sum_le_length_mul_max periodicCounts M_max hmax
    have hpc_len : periodicCounts.length ≤ K₀ + 1 := by omega
    have hmod_sum : (modulatedBlocks hStar defects periodicCounts).sum =
        (defects.map List.sum).sum + periodicCounts.sum * hStar :=
      modulatedBlocks_sum hStar hlen
    have hmul1 : periodicCounts.sum * hStar ≤ (K₀ + 1) * M_max * hStar :=
      Nat.mul_le_mul_right hStar (hpc_sum.trans (Nat.mul_le_mul_right M_max hpc_len))
    have hmul2 : (K₀ + 1) * M_max * hStar = (K₀ + 1) * hStar * M_max := by ring
    calc N = (modulatedBlocks hStar defects periodicCounts).sum := hB_sum.symm
      _ = (defects.map List.sum).sum + periodicCounts.sum * hStar := hmod_sum
      _ ≤ D₀ + (K₀ + 1) * hStar * M_max := by
        exact Nat.add_le_add hdef_sum (hmul1.trans_eq hmul2)
  · let B₀ := modulatedBlocks hStar defects periodicCounts
    let B := modulatedBlocks hStar (initD ++ [D_last]) (initC ++ [M_max])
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
      modulatedBlocks_even_length hStar (fun D hD' ↦ (hD D hD').1) (fun M hM' ↦ (hM M hM').1)
    have hB_sum_eq : B.sum = N := by
      have hs : B.sum = B₀.sum := by
        rw [hB_eq, hB₀_eq, List.sum_append, List.sum_append, Nat.add_comm]
      exact hs.trans hB_sum
    have hE_rot : energy B.sum p J (stateOfBlocks B) = energy B₀.sum p J (stateOfBlocks B₀) := by
      have hrot_en := energy_stateOfBlocks_rotate B₀ hB₀_ev pre.length p J
      rw [← hB_rot] at hrot_en
      exact hrot_en
    refine ⟨hB_sum_eq, ?_⟩
    rw [renormalizedEnergy_apply, renormalizedEnergy_apply, hE_rot, hB_sum_eq, ← hE p J]

private theorem exists_defect_of_minRenormEnergyMod {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h) :
    ∃ (K_cut K₀ D₀ : ℕ) (C : ℝ),
      0 < C ∧
      ∀ (j : ZMod (2 * hStar)) (K : ℕ), K_cut ≤ K →
        ∃ (D : List ℕ) (M_max : ℕ),
          2 ≤ M_max ∧
          2 * K * hStar + modRep hStar j ≤ D₀ + (K₀ + 1) * hStar * M_max ∧
          Even D.length ∧ (∀ b ∈ D, 0 < b) ∧
          D.sum = 2 * K * hStar + modRep hStar j ∧
          (D.sum : ZMod (2 * hStar)) = j ∧
          ∀ M : ℕ, Even M →
            renormalizedEnergy (singleDefectBlocks hStar D M).sum p J hStar
              (stateOfBlocks (singleDefectBlocks hStar D M)) ≤
              minRenormEnergyMod p J hStar j K + C * (M_max : ℝ) ^ (-p) := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  obtain ⟨C₁, _, hC₁⟩ := exists_minRenormalizedEnergy_upper_bound hp J hhStar
  obtain ⟨K₀, hdecomp⟩ := exists_modulated_groundState_last_max hp hJ hregime huniq (C₁ := C₁)
  let D₀ := (1 + hStar) * K₀ + K₀ * 2 * hStar
  obtain ⟨C, hC_pos, hloc⟩ := modulated_lastBlock_localization hp J hhStar D₀
  let K_cut := max D₀ (2 * hStar) + 1
  refine ⟨K_cut, K₀, D₀, C, hC_pos, fun j K hK ↦ ?_⟩
  let N := 2 * K * hStar + modRep hStar j
  have hN_pos : 0 < N := by
    have := modRep_pos hStar j
    omega
  have hN_big : max D₀ (2 * hStar) < N := by
    have hpos_rep := modRep_pos hStar j
    have hK_mul : K_cut ≤ 2 * K * hStar := by
      have : K_cut ≤ K * (2 * hStar) := by nlinarith
      nlinarith
    dsimp only [K_cut, D₀] at hK_mul ⊢
    omega
  obtain ⟨σ, hσ⟩ := exists_minRenormalizedEnergy N p J hStar
  have hσ_le : renormalizedEnergy N p J hStar σ ≤ C₁ := hσ.symm ▸ hC₁ N hN_pos
  obtain ⟨initD, initC, D_last, M_max, hinit_len, hD, hC_mem, hM_ev, hM_ge2, hsum_D, hN_le,
      hB_sum, hB_en⟩ :=
    hdecomp N hN_big σ hσ_le
  let D := modulatedBlocks hStar (initD ++ [D_last]) (initC ++ [M_max])
  have hD_ev : Even D.length :=
    modulatedBlocks_even_length hStar
      (fun D' hD' ↦ by
        simp only [List.mem_append, List.mem_singleton] at hD'
        rcases hD' with hD' | hEq
        · exact (hD D' (List.mem_cons_of_mem _ hD')).1
        · exact hEq ▸ (hD D_last (List.mem_cons_self ..)).1)
      (fun M' hM' ↦ by
        simp only [List.mem_append, List.mem_singleton] at hM'
        rcases hM' with hM' | rfl
        · exact (hC_mem M' hM').1
        · exact hM_ev)
  have hD_pos : ∀ b ∈ D, 0 < b :=
    modulatedBlocks_pos hhStar fun D' hD' ↦ by
      simp only [List.mem_append, List.mem_singleton] at hD'
      rcases hD' with hD' | hEq
      · exact (hD D' (List.mem_cons_of_mem _ hD')).2
      · exact hEq ▸ (hD D_last (List.mem_cons_self ..)).2
  have hD_cast : (D.sum : ZMod (2 * hStar)) = j := by
    rw [hB_sum]
    dsimp only [N]
    push_cast
    rw [show (2 : ZMod (2 * hStar)) * (K : ZMod (2 * hStar)) * (hStar : ZMod (2 * hStar)) =
        (K : ZMod (2 * hStar)) * ((2 * hStar : ℕ) : ZMod (2 * hStar)) by push_cast; ring,
      ZMod.natCast_self, mul_zero, zero_add, modRep_cast]
  refine ⟨D, M_max, hM_ge2, hN_le, hD_ev, hD_pos, hB_sum, hD_cast, fun M hMeven ↦ ?_⟩
  let B' := modulatedBlocks hStar (initD ++ [D_last]) (initC ++ [M_max + M])
  have hB'_eq : singleDefectBlocks hStar D M = B' := by
    dsimp only [D, B']
    rw [singleDefectBlocks_def, modulatedBlocks_append hStar hinit_len,
      modulatedBlocks_append hStar hinit_len, modulatedBlocks_singleton,
      modulatedBlocks_singleton, List.replicate_add]
    simp [List.append_assoc]
  have hloc_inst := (hloc initD initC D_last M_max (M_max + M) hinit_len hD
    (fun K' hK' ↦ ⟨(hC_mem K' hK').1, by have := (hC_mem K' hK').2; omega⟩)
    hsum_D hM_ev (hM_ev.add hMeven) (by omega) (Nat.le_add_right _ _)).2
  have hdiff : renormalizedEnergy B'.sum p J hStar (stateOfBlocks B') -
      renormalizedEnergy D.sum p J hStar (stateOfBlocks D) ≤ C * (M_max : ℝ) ^ (-p) := by
    have habs := (abs_sub_le_iff.mp hloc_inst).2
    rw [renormalizedEnergy_apply, renormalizedEnergy_apply]
    dsimp only [D, B'] at habs ⊢
    linarith
  rw [hB'_eq]
  have hmin_eq : renormalizedEnergy D.sum p J hStar (stateOfBlocks D) =
      minRenormEnergyMod p J hStar j K := by
    rw [minRenormEnergyMod_apply]
    exact hB_en.trans hσ
  linarith

private theorem minRenormEnergyMod_bounded {p : ℝ} (hp : 1 < p) (J : ℝ) {hStar : ℕ}
    [NeZero hStar] (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    (j : ZMod (2 * hStar)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ K : ℕ, 0 ≤ minRenormEnergyMod p J hStar j K) ∧
      (∀ K : ℕ, minRenormEnergyMod p J hStar j K ≤ C₁) := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_minRenormalizedEnergy_upper_bound hp J hhStar
  refine ⟨C₁, hC₁_pos, fun K ↦ minRenormalizedEnergy_nonneg hp hregime hmin _, fun K ↦ ?_⟩
  apply hC₁
  have := modRep_pos hStar j
  omega

private theorem bddAbove_tailInf {p : ℝ} (hp : 1 < p) (J : ℝ) {hStar : ℕ} [NeZero hStar]
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    (j : ZMod (2 * hStar)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ n : ℕ, 0 ≤ sInf (minRenormEnergyMod p J hStar j '' Set.Ici n)) ∧
      (∀ n : ℕ, sInf (minRenormEnergyMod p J hStar j '' Set.Ici n) ≤ C₁) ∧
      BddAbove (Set.range fun n : ℕ ↦ sInf (minRenormEnergyMod p J hStar j '' Set.Ici n)) := by
  obtain ⟨C₁, hC₁_pos, hnn, hle⟩ := minRenormEnergyMod_bounded hp J hregime hmin j
  have hinf_nn : ∀ n : ℕ, 0 ≤ sInf (minRenormEnergyMod p J hStar j '' Set.Ici n) := fun n ↦
    le_csInf ⟨minRenormEnergyMod p J hStar j n, n, Set.mem_Ici.mpr le_rfl, rfl⟩
      fun _ ⟨k, _, hk⟩ ↦ hk ▸ hnn k
  have hinf_le : ∀ n : ℕ, sInf (minRenormEnergyMod p J hStar j '' Set.Ici n) ≤ C₁ := fun n ↦
    have hbdd_lo : BddBelow (minRenormEnergyMod p J hStar j '' Set.Ici n) :=
      ⟨0, fun _ ⟨k, _, hk⟩ ↦ hk ▸ hnn k⟩
    (csInf_le hbdd_lo ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩).trans (hle n)
  exact ⟨C₁, hC₁_pos, hinf_nn, hinf_le, ⟨C₁, fun _ ⟨n, hn⟩ ↦ hn ▸ hinf_le n⟩⟩

/-- Existence of the limit defining the anti-phase energy density `φ(j)` along
`2 * K * hStar + modRep hStar j` as `K → ∞`. -/
theorem tendsto_minRenormEnergyMod {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    (j : ZMod (2 * hStar)) :
    Tendsto (minRenormEnergyMod p J hStar j) atTop (nhds (antiPhaseDensity p J hStar j)) := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h :=
    fun h hh ↦ if heq : h = hStar then heq ▸ le_rfl else (huniq h hh heq).le
  obtain ⟨C₁, _, hnn, _⟩ := minRenormEnergyMod_bounded hp J hregime hmin j
  obtain ⟨_, _, _, _, hbdd⟩ := bddAbove_tailInf hp J hregime hmin j
  obtain ⟨K_cut, K₀, D₀, C, hC_pos, hdef⟩ :=
    exists_defect_of_minRenormEnergyMod hp hJ hregime huniq
  let f := minRenormEnergyMod p J hStar j
  let L := antiPhaseDensity p J hStar j
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp0 : 0 < p := by linarith
  have htend_rpow : Tendsto (fun m : ℕ ↦ C * (m : ℝ) ^ (-p)) atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop hp0).comp tendsto_natCast_atTop_atTop
    simpa using ht.const_mul C
  obtain ⟨M_thresh, hM_thresh⟩ := (Metric.tendsto_atTop.mp htend_rpow) (ε / 2) (half_pos hε)
  let K₁ := max K_cut (D₀ + (K₀ + 1) * hStar * M_thresh + 1)
  have hlt_L : L - ε < ⨆ n : ℕ, sInf (f '' Set.Ici n) := by
    rw [← antiPhaseDensity_apply]
    change L - ε < L
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_lt_of_lt_ciSup hlt_L
  have hK₁_inf_le : sInf (f '' Set.Ici K₁) ≤ L :=
    le_ciSup hbdd K₁
  have hK₁_ne : (f '' Set.Ici K₁).Nonempty := ⟨f K₁, K₁, Set.mem_Ici.mpr le_rfl, rfl⟩
  obtain ⟨y, ⟨K₂, hK₂_mem, rfl⟩, hy_lt⟩ :=
    exists_lt_of_csInf_lt hK₁_ne (hK₁_inf_le.trans_lt (by linarith : L < L + ε / 2))
  have hK₂_ge_cut : K_cut ≤ K₂ := (le_max_left _ _).trans hK₂_mem
  have hK₂_ge_thresh : D₀ + (K₀ + 1) * hStar * M_thresh < 2 * K₂ * hStar + modRep hStar j := by
    have h1 : D₀ + (K₀ + 1) * hStar * M_thresh + 1 ≤ K₂ := (le_max_right _ _).trans hK₂_mem
    have h2 : K₂ ≤ 2 * K₂ * hStar := by nlinarith
    have h3 := modRep_pos hStar j
    omega
  obtain ⟨D, M_max, hM_ge2, hN_le, _, _, hD_sum, _, hD_en⟩ := hdef j K₂ hK₂_ge_cut
  have hM_ge_thresh : M_thresh ≤ M_max := by
    have hmul : (K₀ + 1) * hStar * M_thresh ≤ (K₀ + 1) * hStar * M_max := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hC_err : C * (M_max : ℝ) ^ (-p) < ε / 2 := by
    have hdist := hM_thresh M_max hM_ge_thresh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_pos.le
      (Real.rpow_nonneg (Nat.cast_nonneg M_max) _))] at hdist
    exact hdist
  refine ⟨max N₀ K₂, fun K' hK' ↦ ?_⟩
  have hK'_N₀ : N₀ ≤ K' := (le_max_left N₀ K₂).trans hK'
  have hK'_K₂ : K₂ ≤ K' := (le_max_right N₀ K₂).trans hK'
  have hlo : L - ε < f K' := by
    have hle : sInf (f '' Set.Ici N₀) ≤ f K' := csInf_le ⟨0, fun _ ⟨k, _, hk⟩ ↦ hk ▸ hnn k⟩
      ⟨K', hK'_N₀, rfl⟩
    exact hN₀.trans_le hle
  have hhi : f K' < L + ε := by
    let M := 2 * (K' - K₂)
    have hMeven : Even M := ⟨K' - K₂, by ring⟩
    have hB_sum : (singleDefectBlocks hStar D M).sum = 2 * K' * hStar + modRep hStar j := by
      rw [singleDefectBlocks_sum, hD_sum]
      dsimp only [M]
      zify [hK'_K₂]
      ring
    have hmin_le : f K' ≤ renormalizedEnergy (singleDefectBlocks hStar D M).sum p J hStar
        (stateOfBlocks (singleDefectBlocks hStar D M)) := by
      dsimp only [f]
      rw [minRenormEnergyMod_apply, ← hB_sum]
      exact minRenormalizedEnergy_le _ p J hStar _
    have hstep := hD_en M hMeven
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Arbitrary modular sequence convergence: for any sequence `N m → ∞` satisfying
`(N m : ZMod (2 * hStar)) = j`, `minRenormalizedEnergy (N m) p J hStar` converges to
`antiPhaseDensity p J hStar j`. -/
theorem tendsto_minRenormalizedEnergy_of_modEq {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ}
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m : ℕ, (N m : ZMod (2 * hStar)) = j) :
    Tendsto (fun m ↦ minRenormalizedEnergy (N m) p J hStar) atTop
      (nhds (antiPhaseDensity p J hStar j)) := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  let K : ℕ → ℕ := fun m ↦ (N m - modRep hStar j) / (2 * hStar)
  have hK_top : Tendsto K atTop atTop := by
    rw [tendsto_atTop_atTop] at hN_top ⊢
    intro B
    obtain ⟨m₀, hm₀⟩ := hN_top (2 * (B + 1) * hStar)
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have hNm := hm₀ m hm
    have hrep_le := modRep_le hStar j
    have hsub : 2 * hStar * B ≤ N m - modRep hStar j := by
      have : 2 * (B + 1) * hStar = 2 * hStar * B + 2 * hStar := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * hStar)).mpr (by linarith)
  have htend_K : Tendsto (fun m ↦ minRenormEnergyMod p J hStar j (K m)) atTop
      (nhds (antiPhaseDensity p J hStar j)) :=
    (tendsto_minRenormEnergyMod hp hJ hregime huniq j).comp hK_top
  refine htend_K.congr' ?_
  filter_upwards [hN_top.eventually_ge_atTop (2 * hStar)] with m hm
  have hrep_le := modRep_le hStar j
  have hmod_eq : (modRep hStar j : ZMod (2 * hStar)) = (N m : ZMod (2 * hStar)) := by
    rw [hN_mod m, modRep_cast]
  have hdvd_int : ((2 * hStar : ℕ) : ℤ) ∣ ((N m : ℤ) - (modRep hStar j : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (modRep hStar j) (N m) (2 * hStar)).mp
      (by simpa using hmod_eq)
  have hdvd : 2 * hStar ∣ (N m - modRep hStar j) := by
    obtain ⟨q, hq⟩ := hdvd_int
    have hq_nn : 0 ≤ q := by
      have h1 : (0 : ℤ) ≤ (N m : ℤ) - (modRep hStar j : ℤ) := by omega
      have h2 : (0 : ℤ) < ((2 * hStar : ℕ) : ℤ) := by positivity
      nlinarith
    lift q to ℕ using hq_nn
    refine ⟨q, ?_⟩
    omega
  have heq : 2 * K m * hStar + modRep hStar j = N m := by
    have hmul : 2 * K m * hStar = (2 * hStar) * K m := by ring
    rw [hmul, Nat.mul_div_cancel' hdvd]
    omega
  rw [minRenormEnergyMod_apply, heq]

/-! ### Remark 3.7(ii): Zero at `0` and strict positivity away from `0` -/

/-- Vanishing of the anti-phase energy density at `0 : ZMod (2 * hStar)`. -/
theorem antiPhaseDensity_zero {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h) :
    antiPhaseDensity p J hStar 0 = 0 := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have hmod0 : ∀ K : ℕ, minRenormEnergyMod p J hStar 0 K = 0 := fun K ↦ by
    rw [minRenormEnergyMod_apply, modRep_zero]
    have hN : 2 * K * hStar + 2 * hStar = 2 * (K + 1) * hStar := by ring
    rw [hN]
    refine le_antisymm ?_ (minRenormalizedEnergy_nonneg hp hregime hmin _)
    let M := 2 * (K + 1)
    let σ : ZMod (2 * (K + 1) * hStar) → Bool :=
      fun i ↦ stateOfBlocks (List.replicate M hStar) (ZMod.cast i)
    have hsum : (List.replicate M hStar).sum = 2 * (K + 1) * hStar := by simp [M]
    have hE : energy (2 * (K + 1) * hStar) p J σ =
        ((2 * (K + 1) * hStar : ℕ) : ℝ) * periodicEnergyPerSite p J hStar := by
      have hcast := energy_cast_eq hsum.symm p J (stateOfBlocks (List.replicate M hStar))
      have hper := energy_periodic_blocks_eq hhStar (⟨K + 1, by simp [M]; ring⟩ : Even M)
        (by dsimp [M]; omega) hp J
      change energy (2 * (K + 1) * hStar) p J σ = _
      rw [hcast, hper, hsum]
    have hren : renormalizedEnergy (2 * (K + 1) * hStar) p J hStar σ = 0 := by
      rw [renormalizedEnergy_apply, hE, sub_self]
    exact hren ▸ minRenormalizedEnergy_le _ p J hStar σ
  rw [antiPhaseDensity_apply]
  have hinf0 : ∀ n : ℕ, sInf (minRenormEnergyMod p J hStar 0 '' Set.Ici n) = 0 := fun n ↦ by
    have hbdd_lo : BddBelow (minRenormEnergyMod p J hStar 0 '' Set.Ici n) :=
      ⟨0, fun _ ⟨k, _, hk⟩ ↦ hk ▸ (hmod0 k).ge⟩
    refine le_antisymm ?_
      (le_csInf ⟨minRenormEnergyMod p J hStar 0 n, n, Set.mem_Ici.mpr le_rfl, rfl⟩
        fun _ ⟨k, _, hk⟩ ↦ hk ▸ (hmod0 k).ge)
    exact (csInf_le hbdd_lo ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩).trans (hmod0 n).le
  simp_rw [hinf0]
  simp

/-- Nonnegativity of `antiPhaseDensity p J hStar j` for all `j : ZMod (2 * hStar)`. -/
theorem antiPhaseDensity_nonneg {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    (j : ZMod (2 * hStar)) :
    0 ≤ antiPhaseDensity p J hStar j := by
  obtain ⟨_, _, hinf_nn, _, hbdd⟩ := bddAbove_tailInf hp J hregime hmin j
  rw [antiPhaseDensity_apply]
  exact (hinf_nn 0).trans (le_ciSup hbdd 0)

/-- Uniform strict positivity `0 < antiPhaseDensity p J hStar j` whenever `j ≠ 0` in
`ZMod (2 * hStar)`. -/
theorem antiPhaseDensity_pos {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} (hj : j ≠ 0) :
    0 < antiPhaseDensity p J hStar j := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h :=
    fun h hh ↦ if heq : h = hStar then heq ▸ le_rfl else (huniq h hh heq).le
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := groundState_unique_and_gap hp hJ hregime hhStar huniq
  have hgap : ∀ k : ℕ, 0 < k → ∀ τ : ZMod (2 * k * hStar) → Bool,
      ¬ IsPeriodicGroundState (2 * k * hStar) hStar τ →
        Δ ≤ renormalizedEnergy (2 * k * hStar) p J hStar τ := fun k hk τ hnot ↦ by
    rw [renormalizedEnergy_apply, ← (hΔ k hk).1]
    exact ((hΔ k hk).2.2 τ hnot).le
  have hrep_pos := modRep_pos hStar j
  have hrep_lt := modRep_lt_of_ne_zero hj
  have hlb : ∀ K : ℕ, Δ / (2 * (hStar : ℝ)) ≤ minRenormEnergyMod p J hStar j K := fun K ↦ by
    rw [minRenormEnergyMod_apply]
    let N := 2 * K * hStar + modRep hStar j
    have hN : 0 < N := by omega
    have hndvd : ¬ (2 * hStar ∣ N) := by
      intro hdvd
      have hmod : N % (2 * hStar) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hcalc : N % (2 * hStar) = modRep hStar j := by
        have hN_eq : N = modRep hStar j + K * (2 * hStar) := by dsimp only [N]; ring
        rw [hN_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrep_lt]
      omega
    obtain ⟨σ, hσ⟩ := exists_minRenormalizedEnergy N p J hStar
    rw [← hσ]
    exact renormalizedEnergy_ge_of_not_dvd hp hhStar hgap hN hndvd σ
  obtain ⟨_, _, _, _, hbdd⟩ := bddAbove_tailInf hp J hregime hmin j
  have hinf_lb : Δ / (2 * (hStar : ℝ)) ≤ sInf (minRenormEnergyMod p J hStar j '' Set.Ici 0) :=
    le_csInf ⟨minRenormEnergyMod p J hStar j 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
      fun _ ⟨k, _, hk⟩ ↦ hk ▸ hlb k
  have hpos_lb : 0 < Δ / (2 * (hStar : ℝ)) := by positivity
  rw [antiPhaseDensity_apply]
  exact hpos_lb.trans_le (hinf_lb.trans (le_ciSup hbdd 0))

/-! ### Single-defect recovery approximation, Remark 3.7(iii) subadditivity, and lower bound -/

/-- Single-defect recovery approximation: for any `j : ZMod (2 * hStar)` and `ε > 0`, there exist
an even positive defect array `D` with `(D.sum : ZMod (2 * hStar)) = j` and a threshold `M₀ ≥ 2`
such that `renormalizedEnergy` of `singleDefectBlocks hStar D M` stays below `φ(j) + ε` for all
even `M ≥ M₀`. -/
theorem exists_defect_renormalizedEnergy_le {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    (j : ZMod (2 * hStar)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : List ℕ) (M₀ : ℕ),
      Even M₀ ∧ 2 ≤ M₀ ∧ Even D.length ∧ (∀ b ∈ D, 0 < b) ∧
      (D.sum : ZMod (2 * hStar)) = j ∧
      ∀ M : ℕ, Even M → M₀ ≤ M →
        renormalizedEnergy (singleDefectBlocks hStar D M).sum p J hStar
          (stateOfBlocks (singleDefectBlocks hStar D M)) ≤
          antiPhaseDensity p J hStar j + ε := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  obtain ⟨K_cut, K₀, D₀, C, hC_pos, hdef⟩ :=
    exists_defect_of_minRenormEnergyMod hp hJ hregime huniq
  have hp0 : 0 < p := by linarith
  have htend_rpow : Tendsto (fun m : ℕ ↦ C * (m : ℝ) ^ (-p)) atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop hp0).comp tendsto_natCast_atTop_atTop
    simpa using ht.const_mul C
  obtain ⟨M_thresh, hM_thresh⟩ := (Metric.tendsto_atTop.mp htend_rpow) (ε / 2) (half_pos hε)
  obtain ⟨K_lim, hK_lim⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_minRenormEnergyMod hp hJ hregime huniq j))
      (ε / 2) (half_pos hε)
  let K := max (max K_cut K_lim) (D₀ + (K₀ + 1) * hStar * M_thresh + 1)
  have hK_cut : K_cut ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK_lim_le : K_lim ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK_big : D₀ + (K₀ + 1) * hStar * M_thresh < 2 * K * hStar + modRep hStar j := by
    have h1 : D₀ + (K₀ + 1) * hStar * M_thresh + 1 ≤ K := le_max_right _ _
    have h2 : K ≤ 2 * K * hStar := by nlinarith
    have h3 := modRep_pos hStar j
    omega
  obtain ⟨D, M_max, _, hN_le, hD_ev, hD_pos, _, hD_cast, hD_en⟩ := hdef j K hK_cut
  have hM_ge_thresh : M_thresh ≤ M_max := by
    have hmul : (K₀ + 1) * hStar * M_thresh ≤ (K₀ + 1) * hStar * M_max := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hC_err : C * (M_max : ℝ) ^ (-p) < ε / 2 := by
    have hdist := hM_thresh M_max hM_ge_thresh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_pos.le
      (Real.rpow_nonneg (Nat.cast_nonneg M_max) _))] at hdist
    exact hdist
  have hmod_le : minRenormEnergyMod p J hStar j K < antiPhaseDensity p J hStar j + ε / 2 := by
    have hdist := hK_lim K hK_lim_le
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  refine ⟨D, 2, ⟨1, rfl⟩, le_rfl, hD_ev, hD_pos, hD_cast, fun M hMeven _ ↦ ?_⟩
  linarith [hD_en M hMeven]

/-- Subadditivity `φ(j + k) ≤ φ(j) + φ(k)` of the anti-phase energy density. -/
theorem antiPhaseDensity_add_le {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    (j k : ZMod (2 * hStar)) :
    antiPhaseDensity p J hStar (j + k) ≤
      antiPhaseDensity p J hStar j + antiPhaseDensity p J hStar k := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨D_j, M₀_j, _, _, hDj_ev, hDj_pos, hDj_cast, hDj_le⟩ :=
    exists_defect_renormalizedEnergy_le hp hJ hregime huniq j (by linarith : 0 < ε / 3)
  obtain ⟨D_k, M₀_k, _, _, hDk_ev, hDk_pos, hDk_cast, hDk_le⟩ :=
    exists_defect_renormalizedEnergy_le hp hJ hregime huniq k (by linarith : 0 < ε / 3)
  let D₀ := D_j.sum + D_k.sum
  obtain ⟨C, _, hdec⟩ := iterated_decoupling_renormalized hp J hhStar D₀
  let B : ℕ → List ℕ := fun n ↦ modulatedBlocks hStar [D_j, D_k] [2 * (n + 1), 2 * (n + 1)]
  have hB_top : Tendsto (fun n ↦ (B n).sum) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨M, fun n hn ↦ ?_⟩
    have hsum : (B n).sum = D_j.sum + D_k.sum + (2 * (n + 1) + 2 * (n + 1)) * hStar := by
      simpa [B] using modulatedBlocks_sum hStar (defects := [D_j, D_k])
        (periodicCounts := [2 * (n + 1), 2 * (n + 1)]) rfl
    have hmul : n ≤ (2 * (n + 1) + 2 * (n + 1)) * hStar := by nlinarith
    omega
  have hB_mod : ∀ n : ℕ, ((B n).sum : ZMod (2 * hStar)) = j + k := fun n ↦ by
    have hsum : (B n).sum = D_j.sum + D_k.sum + (2 * (n + 1)) * (2 * hStar) := by
      have h0 : (B n).sum = D_j.sum + D_k.sum + (2 * (n + 1) + 2 * (n + 1)) * hStar := by
        simpa [B] using modulatedBlocks_sum hStar (defects := [D_j, D_k])
          (periodicCounts := [2 * (n + 1), 2 * (n + 1)]) rfl
      rw [h0]
      ring
    rw [hsum, Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      hDj_cast, hDk_cast]
  have htend_lhs : Tendsto (fun n ↦ minRenormalizedEnergy (B n).sum p J hStar) atTop
      (nhds (antiPhaseDensity p J hStar (j + k))) :=
    tendsto_minRenormalizedEnergy_of_modEq hp hJ hregime huniq hB_top hB_mod
  have htend_err : Tendsto (fun n : ℕ ↦ C * 2 * ((2 * (n + 1) : ℕ) : ℝ) ^ (1 - p))
      atTop (nhds 0) := by
    have hp1 : 0 < p - 1 := by linarith
    have harg : Tendsto (fun n : ℕ ↦ ((2 * (n + 1) : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro x
      obtain ⟨N, hN⟩ := exists_nat_ge x
      refine ⟨N, fun n hn ↦ hN.trans (by exact_mod_cast (by omega : N ≤ 2 * (n + 1)))⟩
    have hpow : Tendsto (fun n : ℕ ↦ ((2 * (n + 1) : ℕ) : ℝ) ^ (1 - p)) atTop (nhds 0) := by
      refine ((tendsto_rpow_neg_atTop hp1).comp harg).congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      rw [neg_sub]
    simpa using hpow.const_mul (C * 2)
  have htend_rhs : Tendsto (fun n : ℕ ↦ antiPhaseDensity p J hStar j +
      antiPhaseDensity p J hStar k + (2 / 3 : ℝ) * ε +
      C * 2 * ((2 * (n + 1) : ℕ) : ℝ) ^ (1 - p)) atTop
      (nhds (antiPhaseDensity p J hStar j + antiPhaseDensity p J hStar k + (2 / 3 : ℝ) * ε)) := by
    simpa using tendsto_const_nhds.add htend_err
  have hev_le : ∀ᶠ n : ℕ in atTop, minRenormalizedEnergy (B n).sum p J hStar ≤
      antiPhaseDensity p J hStar j + antiPhaseDensity p J hStar k + (2 / 3 : ℝ) * ε +
      C * 2 * ((2 * (n + 1) : ℕ) : ℝ) ^ (1 - p) := by
    rw [eventually_atTop]
    refine ⟨max M₀_j M₀_k, fun n hn ↦ ?_⟩
    let m := 2 * (n + 1)
    have hD_mem : ∀ D ∈ ([D_j, D_k] : List (List ℕ)), Even D.length ∧ ∀ b ∈ D, 0 < b :=
      fun D hD ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl
        · exact ⟨hDj_ev, hDj_pos⟩
        · exact ⟨hDk_ev, hDk_pos⟩
    have hM_mem : ∀ M ∈ ([m, m] : List ℕ), Even M ∧ 0 < M := fun M hM ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl <;> exact ⟨⟨n + 1, by dsimp [m]; ring⟩, by dsimp [m]; omega⟩
    have hm_le : ∀ M ∈ ([m, m] : List ℕ), m ≤ M := fun M hM ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl <;> exact le_rfl
    obtain ⟨Ms, hMs_len, hMs_bd, hdec_est⟩ := hdec [D_j, D_k] [m, m] rfl (by simp)
      hD_mem hM_mem (by simp [D₀]) m (by dsimp [m]; omega) hm_le
    rcases Ms with _ | ⟨M₁, Ms'⟩
    · simp at hMs_len
    rcases Ms' with _ | ⟨M₂, Ms''⟩
    · simp at hMs_len
    rcases Ms'' with _ | ⟨_, _⟩
    · have hM₁ := hMs_bd M₁ (by simp)
      have hM₂ := hMs_bd M₂ (by simp)
      have hM₁_ge : M₀_j ≤ M₁ := by
        have h1 : M₀_j ≤ m := (le_max_left M₀_j M₀_k).trans (by dsimp [m]; omega)
        have h2 : m ≤ ([m, m] : List ℕ).sum := by simp
        exact h1.trans (h2.trans hM₁.2.1)
      have hM₂_ge : M₀_k ≤ M₂ := by
        have h1 : M₀_k ≤ m := (le_max_right M₀_j M₀_k).trans (by dsimp [m]; omega)
        have h2 : m ≤ ([m, m] : List ℕ).sum := by simp
        exact h1.trans (h2.trans hM₂.2.1)
      have h1 := hDj_le M₁ hM₁.1 hM₁_ge
      have h2 := hDk_le M₂ hM₂.1 hM₂_ge
      have hB_min : minRenormalizedEnergy (B n).sum p J hStar ≤
          renormalizedEnergy (B n).sum p J hStar (stateOfBlocks (B n)) :=
        minRenormalizedEnergy_le _ p J hStar _
      dsimp only at hdec_est
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
        add_zero, List.length_cons, List.length_nil] at hdec_est
      have hlen2 : ((0 + 1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hlen2] at hdec_est
      have habs := (abs_sub_le_iff.mp hdec_est).1
      simp only [renormalizedEnergy_apply] at h1 h2 hB_min
      dsimp only [B, m] at hB_min habs ⊢
      linarith
    · simp at hMs_len
  have hle_two_thirds : antiPhaseDensity p J hStar (j + k) ≤
      antiPhaseDensity p J hStar j + antiPhaseDensity p J hStar k + (2 / 3 : ℝ) * ε :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs hev_le
  linarith

/-- Finite-sum subadditivity of the anti-phase energy density `φ`. -/
theorem antiPhaseDensity_sum_le {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {ι : Type*} (s : Finset ι) (f : ι → ZMod (2 * hStar)) :
    antiPhaseDensity p J hStar (∑ i ∈ s, f i) ≤
      ∑ i ∈ s, antiPhaseDensity p J hStar (f i) := by
  classical
  have hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h :=
    fun h hh ↦ if heq : h = hStar then heq ▸ le_rfl else (huniq h hh heq).le
  induction s using Finset.induction_on with
  | empty =>
    simp [antiPhaseDensity_zero hp hregime hmin]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (antiPhaseDensity_add_le hp hJ hregime huniq (f a) (∑ i ∈ s, f i)).trans
      (add_le_add le_rfl ih)

/-- Converse lower bound for single-defect sequences: for any sequence `(D m)` with modular sum
`j` and even `(M m) → ∞`, `φ(j)` is bounded above by the `EReal` liminf of the renormalized
energies of `singleDefectBlocks hStar (D m) (M m)`. -/
theorem antiPhaseDensity_le_liminf_singleDefect {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {D : ℕ → List ℕ} {M : ℕ → ℕ}
    (hD_mod : ∀ m : ℕ, ((D m).sum : ZMod (2 * hStar)) = j)
    (hM_even : ∀ m : ℕ, Even (M m)) (hM_top : Tendsto M atTop atTop) :
    (antiPhaseDensity p J hStar j : EReal) ≤
      liminf (fun m : ℕ ↦
        (renormalizedEnergy (singleDefectBlocks hStar (D m) (M m)).sum p J hStar
          (stateOfBlocks (singleDefectBlocks hStar (D m) (M m))) : EReal)) atTop := by
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  let N : ℕ → ℕ := fun m ↦ (singleDefectBlocks hStar (D m) (M m)).sum
  have hN_top : Tendsto N atTop atTop := by
    rw [tendsto_atTop_atTop] at hM_top ⊢
    intro B
    obtain ⟨m₀, hm₀⟩ := hM_top B
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have hMm := hm₀ m hm
    have hmul : B ≤ M m * hStar := hMm.trans (Nat.le_mul_of_pos_right (M m) hhStar)
    have hsum : N m = (D m).sum + M m * hStar := singleDefectBlocks_sum hStar (D m) (M m)
    omega
  have hN_mod : ∀ m : ℕ, (N m : ZMod (2 * hStar)) = j := fun m ↦ by
    have hsum : N m = (D m).sum + M m * hStar := singleDefectBlocks_sum hStar (D m) (M m)
    obtain ⟨k, hk⟩ := hM_even m
    have hM_mul : M m * hStar = k * (2 * hStar) := by rw [hk]; ring
    rw [hsum, hM_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hD_mod m]
  have htend_real := tendsto_minRenormalizedEnergy_of_modEq hp hJ hregime huniq hN_top hN_mod
  have htend_ereal : Tendsto (fun m : ℕ ↦ (minRenormalizedEnergy (N m) p J hStar : EReal))
      atTop (nhds (antiPhaseDensity p J hStar j : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp htend_real
  rw [← htend_ereal.liminf_eq]
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun m ↦ ?_)
  exact EReal.coe_le_coe_iff.mpr (minRenormalizedEnergy_le (N m) p J hStar _)

end Papers.arxiv_2503_16230

end
