module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.Model

import Mathlib.MeasureTheory.Measure.Real

/-!
# Height-Sensitive Process Properties and Single-Token Random Walk

Formalizes Lemma 20 (`Camera-Ready-arXiv-long.tex:2353-2361`, height monotonicity and
single-token random walk transition matrix) and coin-filtration measurability for the
height-sensitive load balancing process (`arXiv:2510.15473v1`, Section 2.1 and Appendix A.1).
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_15473

section HeightAndValidity

/-- The height of a token after `hsMovePos` never exceeds its previous height. -/
theorem hsMovePos_snd_le {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : Subgraph G)
    (hM : M.IsMatching) (cfg : TokenConfig V T) (i : T) :
    (hsMovePos M hM cfg i).2 ≤ cfg.height i := by
  classical
  rw [hsMovePos_def M hM cfg]; dsimp only; split_ifs <;> omega

/-- Height monotonicity in one round (Lemma 20, `Camera-Ready-arXiv-long.tex:2353-2361`,
part 1). -/
theorem hsStep_height_le {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : Subgraph G)
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) (cfg : TokenConfig V T) (i : T) :
    (hsStep M hM coin cfg).height i ≤ cfg.height i :=
  (hsStep_height_eq M hM coin cfg i).trans_le (hsMovePos_snd_le M hM cfg i)

/-- Token heights are antitone along `hsRun` (Lemma 20, `Camera-Ready-arXiv-long.tex:2353-2361`,
part 1). -/
theorem hsRun_height_antitone {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Bool) (cfg₀ : TokenConfig V T)
    (i : T) : Antitone (fun t ↦ (hsRun M hM coins cfg₀ t).height i) :=
  antitone_nat_of_succ_le fun t ↦ by rw [hsRun_succ]; exact hsStep_height_le _ (hM _) _ _ i

/-- Per-edge binary coin at the excess-token height `(cfg.load u + cfg.load v + 1) / 2`. -/
noncomputable def hsExcessCoin {V T : Type*} [Fintype T] (coin : Sym2 V → ℕ → Bool)
    (cfg : TokenConfig V T) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ coin s(u, v) ((cfg.load u + cfg.load v + 1) / 2), fun u v ↦ by
    dsimp only; rw [Sym2.eq_swap, Nat.add_comm (cfg.load u) (cfg.load v)]⟩ e

/-- Definitional unfolding of `hsExcessCoin`. -/
theorem hsExcessCoin_def {V T : Type*} [Fintype T] (coin : Sym2 V → ℕ → Bool)
    (cfg : TokenConfig V T) : hsExcessCoin coin cfg = fun e ↦
      Sym2.lift ⟨fun u v ↦ coin s(u, v) ((cfg.load u + cfg.load v + 1) / 2), fun u v ↦ by
        dsimp only; rw [Sym2.eq_swap, Nat.add_comm (cfg.load u) (cfg.load v)]⟩ e := by rfl

/-- Evaluation of `hsExcessCoin` on an unordered pair `s(u, v)`. -/
@[simp] theorem hsExcessCoin_mk {V T : Type*} [Fintype T] (coin : Sym2 V → ℕ → Bool)
    (cfg : TokenConfig V T) (u v : V) :
    hsExcessCoin coin cfg s(u, v) = coin s(u, v) ((cfg.load u + cfg.load v + 1) / 2) := by
  rw [hsExcessCoin_def coin cfg]
  exact Sym2.lift_mk _ u v

private lemma isValidConfig_height_bij {V T : Type*} [Fintype T] {cfg : TokenConfig V T}
    (hv : IsValidConfig cfg) (u : V) {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ cfg.load u) :
    ∃! i : T, cfg.loc i = u ∧ cfg.height i = h := by
  classical
  obtain ⟨hb, hinj⟩ := (isValidConfig_def cfg).mp hv
  let S := Finset.univ.filter fun i : T ↦ cfg.loc i = u
  have hsub : S.image cfg.height ⊆ Finset.Icc 1 (cfg.load u) := fun k hk ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ((Finset.mem_filter.mp hi).2 ▸ hb i)
  have hcard : (Finset.Icc 1 (cfg.load u)).card ≤ (S.image cfg.height).card := by
    rw [Finset.card_image_of_injOn fun i hi j hj ↦ hinj i j
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm),
      Nat.card_Icc, show S.card = cfg.load u from (TokenConfig.load_def cfg u).symm]; omega
  obtain ⟨i, hi, hhi⟩ := Finset.mem_image.mp
    ((Finset.eq_of_subset_of_card_le hsub hcard) ▸ Finset.mem_Icc.mpr ⟨h1, h2⟩)
  exact ⟨i, ⟨(Finset.mem_filter.mp hi).2, hhi⟩, fun j ⟨hj1, hj2⟩ ↦
    hinj j i (hj1.trans (Finset.mem_filter.mp hi).2.symm) (hj2.trans hhi.symm)⟩

private noncomputable def hsMoveLoad {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (cfg : TokenConfig V T) (u : V) : ℕ := by
  classical
  exact if hu : u ∈ M.support then
    let v := (matching_partner_exists_unique hM hu).choose
    if cfg.load v ≤ cfg.load u then (cfg.load u + cfg.load v) / 2
    else (cfg.load u + cfg.load v + 1) / 2 else cfg.load u

private lemma hsMoveLoad_not_mem {V T : Type*} [Fintype T] {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (cfg : TokenConfig V T) {u : V} (hu : u ∉ M.support) :
    hsMoveLoad M hM cfg u = cfg.load u := by
  classical
  simp [hsMoveLoad, hu]

private lemma hsMoveLoad_adj {V T : Type*} [Fintype T] {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (cfg : TokenConfig V T) {u v : V} (huv : M.Adj u v) :
    hsMoveLoad M hM cfg u = if cfg.load v ≤ cfg.load u then (cfg.load u + cfg.load v) / 2
      else (cfg.load u + cfg.load v + 1) / 2 := by
  classical
  have hu : u ∈ M.support := (Subgraph.mem_support M).mpr ⟨v, huv⟩
  simp [hsMoveLoad, hu, ((matching_partner_exists_unique hM hu).choose_spec.2 v huv).symm]

private lemma hsMovePos_mem_range {V T : Type*} [Fintype T] {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) {cfg : TokenConfig V T} (hv : IsValidConfig cfg) (i : T) :
    1 ≤ (hsMovePos M hM cfg i).2 ∧
      (hsMovePos M hM cfg i).2 ≤ hsMoveLoad M hM cfg (hsMovePos M hM cfg i).1 := by
  obtain ⟨h1, h2⟩ := ((isValidConfig_def cfg).mp hv).1 i
  by_cases hu : cfg.loc i ∈ M.support
  · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM hu
    rw [hsMovePos_of_adj hM cfg huv]; split_ifs with hle hh
    · rw [hsMoveLoad_adj hM cfg huv]; simp [hle, h1, hh]
    · rw [hsMoveLoad_adj hM cfg huv.symm]
      simp [show ¬ cfg.load (cfg.loc i) ≤ cfg.load v by omega]; omega
    · rw [hsMoveLoad_adj hM cfg huv]; simp [hle]; omega
  · rw [hsMovePos_of_not_mem hM cfg hu, hsMoveLoad_not_mem hM cfg hu]; exact ⟨h1, h2⟩

private lemma hsMovePos_loc_eq_or_adj {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (cfg : TokenConfig V T) (i : T) :
    (hsMovePos M hM cfg i).1 = cfg.loc i ∨ M.Adj (cfg.loc i) (hsMovePos M hM cfg i).1 := by
  by_cases hu : cfg.loc i ∈ M.support
  · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM hu
    rw [hsMovePos_of_adj hM cfg huv]; split_ifs <;> simp [huv]
  · rw [hsMovePos_of_not_mem hM cfg hu]; exact Or.inl rfl

private lemma hsMovePos_move_gt {V T : Type*} [Fintype T] {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) {cfg : TokenConfig V T} {i : T} {w : V}
    (hw : (hsMovePos M hM cfg i).1 = w) (hadj : M.Adj (cfg.loc i) w) :
    cfg.load w < (hsMovePos M hM cfg i).2 := by
  rw [hsMovePos_of_adj hM cfg hadj] at hw ⊢; split_ifs at hw with hle hh <;>
    first | exact absurd hw (M.adj_sub hadj).ne | (simp only [hle, hh, ↓reduceIte]; omega)

private lemma hsMovePos_inj {V T : Type*} [Fintype T] {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) {cfg : TokenConfig V T} (hv : IsValidConfig cfg) :
    Function.Injective (hsMovePos M hM cfg) := by
  obtain ⟨hb, hinj⟩ := (isValidConfig_def cfg).mp hv; intro i j hij
  rcases eq_or_ne (cfg.loc i) (cfg.loc j) with hloc | hne
  · refine hinj i j hloc ?_; by_cases hu : cfg.loc i ∈ M.support
    · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM hu
      rw [hsMovePos_of_adj hM cfg huv, hsMovePos_of_adj hM cfg (hloc ▸ huv), ← hloc] at hij
      by_cases hle : cfg.load v ≤ cfg.load (cfg.loc i)
      · simp only [hle, ↓reduceIte] at hij; split_ifs at hij
        · exact (Prod.mk.inj hij).2
        · exact absurd (Prod.mk.inj hij).1 (M.adj_sub huv).ne
        · exact absurd (Prod.mk.inj hij).1.symm (M.adj_sub huv).ne
        · have := (Prod.mk.inj hij).2; omega
      · simp only [hle, ↓reduceIte] at hij; exact (Prod.mk.inj hij).2
    · rw [hsMovePos_of_not_mem hM cfg hu, hsMovePos_of_not_mem hM cfg (hloc ▸ hu)] at hij
      exact (Prod.mk.inj hij).2
  · rcases hsMovePos_loc_eq_or_adj M hM cfg i with hi | hi <;>
      rcases hsMovePos_loc_eq_or_adj M hM cfg j with hj | hj
    · exact absurd (hi.symm.trans ((congrArg Prod.fst hij).trans hj)) hne
    · have h1 := (hsMovePos_snd_le M hM cfg i).trans (hb i).2
      have h2 := hsMovePos_move_gt hM ((congrArg Prod.fst hij).symm.trans hi)
        (((congrArg Prod.fst hij).symm.trans hi) ▸ hj); rw [hij] at h1; omega
    · have h1 := (hsMovePos_snd_le M hM cfg j).trans (hb j).2
      have h2 := hsMovePos_move_gt hM ((congrArg Prod.fst hij).trans hj)
        (((congrArg Prod.fst hij).trans hj) ▸ hi); rw [hij] at h2; omega
    · exact absurd ((matching_partner_exists_unique hM ((Subgraph.mem_support M).mpr
        ⟨cfg.loc i, hi.symm⟩)).unique hi.symm ((congrArg Prod.fst hij) ▸ hj.symm)) hne

private lemma hsMovePos_surj {V T : Type*} [Fintype T] {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) {cfg : TokenConfig V T} (hv : IsValidConfig cfg)
    {w : V} {h' : ℕ} (h1 : 1 ≤ h') (h2 : h' ≤ hsMoveLoad M hM cfg w) :
    ∃ i : T, hsMovePos M hM cfg i = (w, h') := by
  by_cases hw : w ∈ M.support
  · obtain ⟨p, hwp, _⟩ := matching_partner_exists_unique hM hw; rw [hsMoveLoad_adj hM cfg hwp] at h2
    by_cases hle : h' ≤ cfg.load w
    · obtain ⟨i, ⟨hl, hh⟩, _⟩ := isValidConfig_height_bij hv w h1 hle
      refine ⟨i, ?_⟩; rw [hsMovePos_of_adj hM cfg (hl ▸ hwp), hl, hh]
      by_cases hc : cfg.load p ≤ cfg.load w <;>
        [simp [hc, show h' ≤ (cfg.load w + cfg.load p) / 2 by simpa [hc] using h2]; simp [hc]]
    · have hn : ¬ cfg.load p ≤ cfg.load w := fun hc ↦ by simp only [hc, ↓reduceIte] at h2; omega
      simp only [hn, ↓reduceIte] at h2
      obtain ⟨i, ⟨hl, hh⟩, _⟩ := isValidConfig_height_bij hv p (by omega)
        (by omega : h' + (cfg.load p - cfg.load w) / 2 ≤ cfg.load p)
      refine ⟨i, ?_⟩; rw [hsMovePos_of_adj hM cfg (hl ▸ hwp.symm), hl, hh]
      simp only [show cfg.load w ≤ cfg.load p by omega, show ¬ h' + (cfg.load p - cfg.load w) / 2
        ≤ (cfg.load p + cfg.load w) / 2 by omega, ↓reduceIte]; exact Prod.ext rfl (by omega)
  · rw [hsMoveLoad_not_mem hM cfg hw] at h2
    obtain ⟨i, ⟨hl, hh⟩, _⟩ := isValidConfig_height_bij hv w h1 h2
    exact ⟨i, by rw [hsMovePos_of_not_mem hM cfg (hl ▸ hw), hl, hh]⟩

private lemma hsShuffleLoc_eq_of_not_mem {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) {w : V} (hw : w ∉ M.support)
    {h' : ℕ} {u : V} (hu : hsShuffleLoc M hM coin u h' = w) : u = w := by
  by_cases hus : u ∈ M.support
  · obtain ⟨q, huq, _⟩ := matching_partner_exists_unique hM hus
    rw [hsShuffleLoc_of_adj hM coin huq h'] at hu; exfalso; split_ifs at hu <;>
      [exact hw (hu ▸ (Subgraph.mem_support M).mpr ⟨u, huq.symm⟩); exact hw (hu ▸ hus)]
  · rwa [hsShuffleLoc_of_not_mem hM coin hus h'] at hu

private lemma hsShuffleLoc_eq_iff {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) {w p : V} (hwp : M.Adj w p)
    (h' : ℕ) (u : V) : hsShuffleLoc M hM coin u h' = w ↔
      (u = w ∧ coin s(w, p) h' = false) ∨ (u = p ∧ coin s(w, p) h' = true) := by
  have hw : w ∈ M.support := (Subgraph.mem_support M).mpr ⟨p, hwp⟩
  by_cases hu : u ∈ M.support
  · obtain ⟨q, huq, _⟩ := matching_partner_exists_unique hM hu
    rw [hsShuffleLoc_of_adj hM coin huq h']; constructor
    · intro h; split_ifs at h with hc
      · rw [h] at huq
        obtain rfl : u = p := (matching_partner_exists_unique hM hw).unique huq.symm hwp
        rw [h, Sym2.eq_swap] at hc; exact Or.inr ⟨rfl, hc⟩
      · subst h; rw [(matching_partner_exists_unique hM hw).unique huq hwp] at hc
        exact Or.inl ⟨rfl, Bool.eq_false_iff.mpr hc⟩
    · rintro (⟨rfl, hc⟩ | ⟨rfl, hc⟩) <;>
        [simp [(matching_partner_exists_unique hM hw).unique huq hwp, hc];
         simp [(matching_partner_exists_unique hM hu).unique huq hwp.symm, Sym2.eq_swap, hc]]
  · rw [hsShuffleLoc_of_not_mem hM coin hu h']
    exact ⟨fun h ↦ absurd (h ▸ hw) hu, fun h ↦ h.elim (fun ⟨he, _⟩ ↦ absurd (he ▸ hw) hu)
      fun ⟨he, _⟩ ↦ absurd (he ▸ (Subgraph.mem_support M).mpr ⟨w, hwp.symm⟩) hu⟩

private lemma hsStep_exists_iff {V T : Type*} [Fintype T] {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) {cfg : TokenConfig V T}
    (hv : IsValidConfig cfg) (w : V) (h' : ℕ) :
    (∃ i : T, (hsStep M hM coin cfg).loc i = w ∧ (hsStep M hM coin cfg).height i = h') ↔
      1 ≤ h' ∧ h' ≤ standardStep M hM (hsExcessCoin coin cfg) cfg.load w := by
  have hmove (u) : (∃ i : T, hsMovePos M hM cfg i = (u, h')) ↔
      1 ≤ h' ∧ h' ≤ hsMoveLoad M hM cfg u :=
    ⟨fun ⟨i, hi⟩ ↦ by simpa [hi] using hsMovePos_mem_range hM hv i,
     fun h ↦ hsMovePos_surj hM hv h.1 h.2⟩
  by_cases hw : w ∈ M.support
  · obtain ⟨p, hwp, _⟩ := matching_partner_exists_unique hM hw
    have h_shuf : (∃ i : T, (hsStep M hM coin cfg).loc i = w ∧ (hsStep M hM coin cfg).height i = h')
        ↔ 1 ≤ h' ∧ (if coin s(w, p) h' = true then h' ≤ hsMoveLoad M hM cfg p
          else h' ≤ hsMoveLoad M hM cfg w) := by
      simp only [hsStep_loc_eq, hsStep_height_eq]; constructor
      · rintro ⟨i, hl, hh⟩; rw [hh, hsShuffleLoc_eq_iff hM coin hwp h'] at hl
        rcases hl with ⟨hu, hc⟩ | ⟨hu, hc⟩ <;> [obtain ⟨h1, h2⟩ := (hmove w).mp ⟨i, Prod.ext hu hh⟩;
          obtain ⟨h1, h2⟩ := (hmove p).mp ⟨i, Prod.ext hu hh⟩] <;> exact ⟨h1, by simp [hc, h2]⟩
      · rintro ⟨h1, h2⟩; by_cases hc : coin s(w, p) h' = true
        · obtain ⟨i, hi⟩ := (hmove p).mpr ⟨h1, by simpa [hc] using h2⟩
          exact ⟨i, by rw [hi, hsShuffleLoc_eq_iff hM coin hwp h']; exact Or.inr ⟨rfl, hc⟩,
            by rw [hi]⟩
        · obtain ⟨i, hi⟩ := (hmove w).mpr ⟨h1, by simpa [hc] using h2⟩
          refine ⟨i, ?_, by rw [hi]⟩
          rw [hi, hsShuffleLoc_eq_iff hM coin hwp h']; exact Or.inl ⟨rfl, Bool.eq_false_iff.mpr hc⟩
    rw [h_shuf, hsMoveLoad_adj hM cfg hwp, hsMoveLoad_adj hM cfg hwp.symm,
      standardStep_of_adj hM _ _ hwp, hsExcessCoin_mk]; refine and_congr_right fun _ ↦ ?_
    by_cases hmid : h' ≤ (cfg.load w + cfg.load p) / 2
    · split_ifs <;> omega
    · by_cases htop : h' = (cfg.load w + cfg.load p + 1) / 2
      · subst htop; rw [Nat.add_comm (cfg.load p) (cfg.load w)]
        by_cases hc : coin s(w, p) ((cfg.load w + cfg.load p + 1) / 2) = true
        · simp [hc]; split_ifs <;> omega
        · simp [hc]
      · split_ifs <;> omega
  · rw [standardStep_of_not_mem hM _ _ hw, ← hsMoveLoad_not_mem hM cfg hw, ← hmove w]
    simp only [hsStep_loc_eq, hsStep_height_eq]
    exact ⟨fun ⟨i, hl, hh⟩ ↦ ⟨i, Prod.ext (hsShuffleLoc_eq_of_not_mem hM coin hw (hh ▸ hl)) hh⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi, hsShuffleLoc_of_not_mem hM coin hw _], by rw [hi]⟩⟩

private lemma hsStep_loc_height_inj {V T : Type*} [Fintype T] {G : SimpleGraph V}
    {M : Subgraph G} (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) {cfg : TokenConfig V T}
    (hv : IsValidConfig cfg) (i j : T)
    (hl : (hsStep M hM coin cfg).loc i = (hsStep M hM coin cfg).loc j)
    (hh : (hsStep M hM coin cfg).height i = (hsStep M hM coin cfg).height j) : i = j := by
  rw [hsStep_loc_eq, hsStep_loc_eq] at hl; rw [hsStep_height_eq, hsStep_height_eq] at hh
  dsimp only at hl hh; refine hsMovePos_inj hM hv (Prod.ext ?_ hh)
  set w := hsShuffleLoc M hM coin (hsMovePos M hM cfg i).1 (hsMovePos M hM cfg i).2
  have hlj : hsShuffleLoc M hM coin (hsMovePos M hM cfg j).1 (hsMovePos M hM cfg i).2 = w :=
    hh ▸ hl.symm
  by_cases hw : w ∈ M.support
  · obtain ⟨p, hwp, _⟩ := matching_partner_exists_unique hM hw
    rcases (hsShuffleLoc_eq_iff hM coin hwp _ _).mp rfl with ⟨hi1, hc⟩ | ⟨hi1, hc⟩ <;>
      rcases (hsShuffleLoc_eq_iff hM coin hwp _ _).mp hlj with ⟨hj1, hc'⟩ | ⟨hj1, hc'⟩ <;>
      first | exact hi1.trans hj1.symm | exact absurd (hc.symm.trans hc') Bool.false_ne_true |
        exact absurd (hc'.symm.trans hc) Bool.false_ne_true
  · exact (hsShuffleLoc_eq_of_not_mem hM coin hw rfl).trans
      (hsShuffleLoc_eq_of_not_mem hM coin hw hlj).symm

/-- `hsStep` updates node loads identically to `standardStep` with `hsExcessCoin`. -/
theorem hsStep_load_eq_standardStep {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool)
    {cfg : TokenConfig V T} (hvalid : IsValidConfig cfg) :
    (hsStep M hM coin cfg).load = standardStep M hM (hsExcessCoin coin cfg) cfg.load := by
  classical
  ext w; rw [TokenConfig.load_def]
  set S := Finset.univ.filter fun i : T ↦ (hsStep M hM coin cfg).loc i = w
  have hinj : Set.InjOn (hsStep M hM coin cfg).height S := fun i hi j hj ↦
    hsStep_loc_height_inj hM coin hvalid i j
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have himg : S.image (hsStep M hM coin cfg).height =
      Finset.Icc 1 (standardStep M hM (hsExcessCoin coin cfg) cfg.load w) := by
    ext h'; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and, S]; exact hsStep_exists_iff hM coin hvalid w h'
  rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]; omega

/-- `hsStep` preserves `IsValidConfig`. -/
theorem hsStep_preserves_isValidConfig {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) {cfg : TokenConfig V T}
    (hvalid : IsValidConfig cfg) : IsValidConfig (hsStep M hM coin cfg) := by
  rw [isValidConfig_def]; refine ⟨fun i ↦ ?_, hsStep_loc_height_inj hM coin hvalid⟩
  rw [hsStep_load_eq_standardStep M hM coin hvalid]
  exact (hsStep_exists_iff hM coin hvalid ((hsStep M hM coin cfg).loc i)
    ((hsStep M hM coin cfg).height i)).mp ⟨i, rfl, rfl⟩

/-- `hsRun` preserves `IsValidConfig` at every round `t`. -/
theorem hsRun_preserves_isValidConfig {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Bool)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀) (t : ℕ) :
    IsValidConfig (hsRun M hM coins cfg₀ t) := by
  induction t with | zero => rwa [hsRun_zero] | succ t ih =>
    rw [hsRun_succ]; exact hsStep_preserves_isValidConfig _ (hM _) _ ih

end HeightAndValidity

section SingleTokenRandomWalk

private lemma measure_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Bool} (hm : Measurable f)
    (hf : P.real {ω | f ω = true} = 1 / 2) (b : Bool) : P {ω | f ω = b} = (1 / 2 : ℝ≥0∞) := by
  have hr : P.real {ω | f ω = b} = 1 / 2 := by
    cases b
    · rw [show {ω | f ω = false} = (f ⁻¹' {true})ᶜ by ext; simp,
        measureReal_compl (hm (MeasurableSet.singleton true)), probReal_univ]
      change 1 - P.real {ω | f ω = true} = 1 / 2; rw [hf]; norm_num
    · exact hf
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def, hr,
    ENNReal.ofReal_div_of_pos two_pos]; norm_num

/-- σ-algebra generated by all height-sensitive coins `coins s e h` up to round `s ≤ t`. -/
@[instance_reducible] def coinFiltration {V Ω : Type*}
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ (s : Set.Iic t) (e : Sym2 V) (h : ℕ), MeasurableSpace.comap (coins s.1 e h) inferInstance

/-- Definitional unfolding of `coinFiltration`. -/
theorem coinFiltration_def {V Ω : Type*}
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (t : ℕ) : coinFiltration coins t =
      ⨆ (s : Set.Iic t) (e : Sym2 V) (h : ℕ),
        MeasurableSpace.comap (coins s.1 e h) inferInstance := by rfl

/-- Monotonicity of `coinFiltration` in the round index `t`. -/
theorem coinFiltration_mono {V Ω : Type*}
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) : Monotone (coinFiltration coins) := fun _ _ ht ↦ by
  rw [coinFiltration_def, coinFiltration_def]
  exact iSup_le fun s ↦ le_iSup_of_le ⟨s.1, s.2.trans ht⟩ le_rfl

/-- Every `coinFiltration coins t` is a sub-σ-algebra of the ambient measurable space. -/
theorem coinFiltration_le {V Ω : Type*} [MeasurableSpace Ω]
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hmeas : ∀ t e h, Measurable (coins t e h)) (t : ℕ) :
    coinFiltration coins t ≤ ‹MeasurableSpace Ω› := by
  rw [coinFiltration_def]; exact iSup_le fun s ↦ iSup_le fun e ↦ iSup_le fun h ↦
    (hmeas s.1 e h).comap_le

/-- Each coin outcome `{ω | coins s e h ω = b}` (`s ≤ t`) is `coinFiltration coins t`-measurable. -/
theorem measurableSet_coinFiltration_coin {V Ω : Type*}
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) {s t : ℕ} (hst : s ≤ t) (e : Sym2 V) (h : ℕ)
    (b : Bool) : MeasurableSet[coinFiltration coins t] {ω | coins s e h ω = b} :=
  (by rw [coinFiltration_def]; exact le_iSup_of_le ⟨s, hst⟩ (le_iSup_of_le e (le_iSup (fun h' ↦
    MeasurableSpace.comap (coins s e h') inferInstance) h)) :
    MeasurableSpace.comap (coins s e h) inferInstance ≤ coinFiltration coins t)
    _ ⟨{b}, trivial, rfl⟩

private lemma hsStep_coin_congr {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) {c₁ c₂ : Sym2 V → ℕ → Bool} (cfg : TokenConfig V T)
    (hc : ∀ e, ∀ h ≤ Finset.univ.sup cfg.height, c₁ e h = c₂ e h) :
    hsStep M hM c₁ cfg = hsStep M hM c₂ cfg := by
  rw [hsStep_eq_shuffle_move, hsStep_eq_shuffle_move]; ext i
  · dsimp only; by_cases hw : (hsMovePos M hM cfg i).1 ∈ M.support
    · obtain ⟨p, hwp, _⟩ := matching_partner_exists_unique hM hw
      rw [hsShuffleLoc_of_adj hM c₁ hwp _, hsShuffleLoc_of_adj hM c₂ hwp _,
        hc s(_, p) _ ((hsMovePos_snd_le M hM cfg i).trans (Finset.le_sup (Finset.mem_univ i)))]
    · rw [hsShuffleLoc_of_not_mem hM c₁ hw _, hsShuffleLoc_of_not_mem hM c₂ hw _]
  · rfl

private lemma countable_tokenConfig {V T : Type*} [Finite V] [Finite T] :
    Countable (TokenConfig V T) :=
  Function.Injective.countable (f := fun c : TokenConfig V T ↦ (c.loc, c.height)) fun _ _ h ↦ by
    ext i <;> [exact congrFun (Prod.ext_iff.mp h).1 i; exact congrFun (Prod.ext_iff.mp h).2 i]

/-- Measurability of one `hsStep` configuration fiber with respect to any sub-σ-algebra `m'`
making the relevant round coins up to maximum token height measurable. -/
theorem measurableSet_hsStep_of_coins {V T Ω : Type*} [Finite V] [Fintype T]
    {m' : MeasurableSpace Ω} {G : SimpleGraph V} (M' : Subgraph G) (hM' : M'.IsMatching)
    {coin : Sym2 V → ℕ → Ω → Bool} (cfg cfg' : TokenConfig V T)
    (hm : ∀ e, ∀ h ≤ Finset.univ.sup cfg.height,
      ∀ b : Bool, MeasurableSet[m'] {ω | coin e h ω = b}) :
    MeasurableSet[m'] {ω | hsStep M' hM' (fun e h ↦ coin e h ω) cfg = cfg'} := by
  classical
  have := Fintype.ofFinite V
  let K : Finset (Sym2 V × ℕ) := Finset.univ ×ˢ Finset.Iic (Finset.univ.sup cfg.height)
  let extC (f : K → Bool) e h : Bool := if hk : (e, h) ∈ K then f ⟨(e, h), hk⟩ else false
  have hcon (f : K → Bool) g (hfg : ∀ p : K, g p.1.1 p.1.2 = f p) :
      hsStep M' hM' g cfg = hsStep M' hM' (extC f) cfg :=
    hsStep_coin_congr M' hM' cfg fun e h hh ↦ by
      have hk : (e, h) ∈ K := Finset.mem_product.mpr ⟨Finset.mem_univ e, Finset.mem_Iic.mpr hh⟩
      simpa [extC, hk] using hfg ⟨(e, h), hk⟩
  rw [show {ω | hsStep M' hM' (fun e h ↦ coin e h ω) cfg = cfg'} =
      ⋃ f ∈ Finset.univ.filter (fun f : K → Bool ↦ hsStep M' hM' (extC f) cfg = cfg'),
        ⋂ p : K, {ω | coin p.1.1 p.1.2 ω = f p} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_iInter, exists_prop]
    exact ⟨fun h ↦ ⟨fun p ↦ coin p.1.1 p.1.2 ω, (hcon _ _ fun _ ↦ rfl).symm.trans h, fun _ ↦ rfl⟩,
      fun ⟨f, hf, hpf⟩ ↦ (hcon f _ hpf).trans hf⟩]
  exact Finset.measurableSet_biUnion _ fun f _ ↦ MeasurableSet.iInter fun p ↦
    hm p.1.1 p.1.2 (Finset.mem_Iic.mp (Finset.mem_product.mp p.2).2) (f p)

/-- Every configuration fiber `{ω | hsRun ... t = cfgTarget}` is
`coinFiltration coins t`-measurable. -/
theorem measurableSet_coinFiltration_hsRun {V T Ω : Type*} [Finite V] [Fintype T]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (t : ℕ)
    (cfgTarget : TokenConfig V T) : MeasurableSet[coinFiltration coins t]
      {ω | hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t = cfgTarget} := by
  classical
  have : Countable (TokenConfig V T) := countable_tokenConfig
  induction t generalizing cfgTarget with
  | zero => by_cases h : cfg₀ = cfgTarget <;> simp [hsRun_zero, h]
  | succ t ih =>
    rw [show {ω | hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (t + 1) = cfgTarget} =
        ⋃ cfg : TokenConfig V T, {ω | hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t = cfg} ∩
          {ω | hsStep (M (t + 1)) (hM (t + 1)) (fun e h ↦ coins (t + 1) e h ω) cfg =
            cfgTarget} by
      ext ω; simp [hsRun_succ]]
    exact MeasurableSet.iUnion fun cfg ↦
      (coinFiltration_mono coins (Nat.le_succ t) _ (ih cfg)).inter
        (measurableSet_hsStep_of_coins (M (t + 1)) (hM (t + 1)) cfg cfgTarget fun e h _ b ↦
          measurableSet_coinFiltration_coin coins le_rfl e h b)

private lemma measurableSet_hsRun_loc {V T Ω : Type*} [Finite V] [Fintype T]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (r : ℕ) (i : T) (w : V) :
    MeasurableSet[coinFiltration coins r]
      {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r).loc i = w} := by
  classical
  have : Countable (TokenConfig V T) := countable_tokenConfig
  rw [show {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r).loc i = w} =
      ⋃ c : {c : TokenConfig V T // c.loc i = w},
        {ω | hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r = c.1} by ext; simp]
  exact MeasurableSet.iUnion fun c ↦ measurableSet_coinFiltration_hsRun M hM coins cfg₀ r c.1

private lemma measure_coin_succ_inter_eq {V Ω : Type*} [MeasurableSpace Ω]
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t : ℕ} (e : Sym2 V) (h : ℕ) (b : Bool) {B : Set Ω}
    (hB : MeasurableSet[coinFiltration coins t] B) :
    P (coins (t + 1) e h ⁻¹' {b} ∩ B) = (1 / 2 : ℝ≥0∞) * P B := by
  let S : Set (ℕ × Sym2 V × ℕ) := {(t + 1, e, h)}; let T : Set (ℕ × Sym2 V × ℕ) := {p | p.1 ≤ t}
  have hind_m : Indep (MeasurableSpace.comap (coins (t + 1) e h) inferInstance)
      (coinFiltration coins t) P := by
    refine indep_of_indep_of_le (hind.indepFun_set S T (Set.disjoint_singleton_left.mpr
        (by simp [T])) fun p ↦ hmeas p.1 p.2.1 p.2.2) ?_ ?_
    · rw [show coins (t + 1) e h = (fun f : S → Bool ↦ f ⟨(t + 1, e, h), rfl⟩) ∘
        (fun ω (p : S) ↦ coins p.1.1 p.1.2.1 p.1.2.2 ω) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    · rw [coinFiltration_def]; refine iSup_le fun s ↦ iSup_le fun e' ↦ iSup_le fun h' ↦ ?_
      rw [show coins s.1 e' h' = (fun f : T → Bool ↦ f ⟨(s.1, e', h'), s.2⟩) ∘
        (fun ω (p : T) ↦ coins p.1.1 p.1.2.1 p.1.2.2 ω) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  rw [(hind_m.indepSet_of_measurableSet ⟨{b}, trivial, rfl⟩ hB).measure_inter_eq_mul,
    show P (coins (t + 1) e h ⁻¹' {b}) = (1 / 2 : ℝ≥0∞) from
      measure_eq_half (hmeas (t + 1) e h) (hfair (t + 1) e h) b]

private lemma hsShuffleLoc_eq_of_mem_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M' : Subgraph G} (hM' : M'.IsMatching) (coin : Sym2 V → ℕ → Bool) {u p v w : V}
    (hup : M'.Adj u p) (hw : w = u ∨ w = p) (hv : v = u ∨ v = p) (h' : ℕ) :
    hsShuffleLoc M' hM' coin w h' = v ↔ coin s(u, p) h' = decide (v ≠ w) := by
  have hne : u ≠ p := (M'.adj_sub hup).ne
  by_cases hc : coin s(u, p) h' = true
  · rcases hw with rfl | rfl <;> [rw [hsShuffleLoc_of_adj hM' coin hup h'];
        rw [hsShuffleLoc_of_adj hM' coin hup.symm h', Sym2.eq_swap]] <;>
      simp only [hc, ↓reduceIte, eq_comm (a := true), decide_eq_true_eq] <;>
      [exact ⟨fun h ↦ h ▸ hne.symm, fun h ↦ (hv.resolve_left h).symm⟩;
       exact ⟨fun h ↦ h ▸ hne, fun h ↦ (hv.resolve_right h).symm⟩]
  · have hcf : coin s(u, p) h' = false := Bool.eq_false_iff.mpr hc
    rcases hw with rfl | rfl <;> [rw [hsShuffleLoc_of_adj hM' coin hup h'];
        rw [hsShuffleLoc_of_adj hM' coin hup.symm h', Sym2.eq_swap]] <;>
      simp only [hcf, eq_comm (a := false), decide_eq_false_iff_not, not_ne_iff] <;> exact eq_comm

private lemma hsMovePos_mem_pair {V T : Type*} [Fintype T] {G : SimpleGraph V} {M' : Subgraph G}
    (hM' : M'.IsMatching) (cfg : TokenConfig V T) {i : T} {u p : V}
    (hloc : cfg.loc i = u) (hup : M'.Adj u p) :
    (hsMovePos M' hM' cfg i).1 = u ∨ (hsMovePos M' hM' cfg i).1 = p := by
  rcases hsMovePos_loc_eq_or_adj M' hM' cfg i with h | h
  · exact Or.inl (h.trans hloc)
  · exact Or.inr ((matching_partner_exists_unique hM'
      ((Subgraph.mem_support M').mpr ⟨p, hup⟩)).unique (hloc ▸ h) hup)

/-- One-step location intersection probability for an `ℱ_t`-measurable configuration `X`. -/
theorem prob_hsStep_loc_inter {V T Ω : Type*} [Finite V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M' : Subgraph G) (hM' : M'.IsMatching)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t : ℕ} {X : Ω → TokenConfig V T}
    (hX : ∀ cfg, MeasurableSet[coinFiltration coins t] {ω | X ω = cfg})
    {u : V} (v : V) (i : T) {A : Set Ω}
    (hA : MeasurableSet[coinFiltration coins t] A) (hAu : A ⊆ {ω | (X ω).loc i = u}) :
    P.real ({ω | (hsStep M' hM' (fun e h ↦ coins (t + 1) e h ω) (X ω)).loc i = v} ∩ A) =
      balancingMatrix M' u v * P.real A := by
  classical
  have := Fintype.ofFinite V
  have : Countable (TokenConfig V T) := countable_tokenConfig
  have hle_fil := coinFiltration_le hmeas t
  let E : Set Ω := {ω | (hsStep M' hM' (fun e h ↦ coins (t + 1) e h ω) (X ω)).loc i = v}
  by_cases hu : u ∈ M'.support
  · obtain ⟨p, hup, _⟩ := matching_partner_exists_unique hM' hu
    have hne_up : u ≠ p := (M'.adj_sub hup).ne
    let B (w : V) (h' : ℕ) : Set Ω := A ∩ {ω | hsMovePos M' hM' (X ω) i = (w, h')}
    have hBm (w h') : MeasurableSet[coinFiltration coins t] (B w h') := hA.inter <| by
      rw [show {ω | hsMovePos M' hM' (X ω) i = (w, h')} =
        ⋃ c : {c : TokenConfig V T // hsMovePos M' hM' c i = (w, h')}, {ω | X ω = c.1} by ext; simp]
      exact MeasurableSet.iUnion fun c ↦ hX c.1
    have hB_disj (w₁ w₂ h₁ h₂) (hne : (w₁, h₁) ≠ (w₂, h₂)) : Disjoint (B w₁ h₁) (B w₂ h₂) :=
      Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ hne (ha.symm.trans hb)
    have hA_eq : A = ⋃ h' : ℕ, (B u h' ∪ B p h') := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_union, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hω ↦ ⟨(hsMovePos M' hM' (X ω) i).2, ?_⟩, fun ⟨_, h⟩ ↦ h.elim And.left And.left⟩
      rcases hsMovePos_mem_pair hM' (X ω) (hAu hω) hup with h | h <;>
        [exact Or.inl ⟨hω, Prod.ext h rfl⟩; exact Or.inr ⟨hω, Prod.ext h rfl⟩]
    by_cases hv : v = u ∨ v = p
    · have hbm : balancingMatrix M' u v = 1 / 2 := by
        rcases hv with rfl | rfl <;>
          [exact balancingMatrix_self_of_mem hu; exact balancingMatrix_of_adj hup]
      let C (h' : ℕ) : Set Ω := (coins (t + 1) s(u, p) h' ⁻¹' {decide (v ≠ u)} ∩ B u h') ∪
        (coins (t + 1) s(u, p) h' ⁻¹' {decide (v ≠ p)} ∩ B p h')
      have hdisj_B (h₁ h₂) (hne : h₁ ≠ h₂) : Disjoint (B u h₁ ∪ B p h₁) (B u h₂ ∪ B p h₂) :=
        Disjoint.union_left
          (Disjoint.union_right
            (hB_disj u u h₁ h₂ (by simp [hne])) (hB_disj u p h₁ h₂ (by simp [hne])))
          (Disjoint.union_right
            (hB_disj p u h₁ h₂ (by simp [hne])) (hB_disj p p h₁ h₂ (by simp [hne])))
      have hset : E ∩ A = ⋃ h', C h' := by
        ext ω; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union,
          C, B, Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun ⟨hl, hω⟩ ↦ ⟨(hsMovePos M' hM' (X ω) i).2, ?_⟩, fun ⟨h', hc⟩ ↦ ?_⟩
        · rcases hsMovePos_mem_pair hM' (X ω) (hAu hω) hup with hw | hw <;>
            have hp : hsMovePos M' hM' (X ω) i = (_, (hsMovePos M' hM' (X ω) i).2) :=
              Prod.ext hw rfl <;>
            rw [hsStep_loc_eq, hp] at hl
          · exact Or.inl ⟨(hsShuffleLoc_eq_of_mem_pair hM' _ hup (Or.inl rfl) hv _).mp hl, hω, hp⟩
          · exact Or.inr ⟨(hsShuffleLoc_eq_of_mem_pair hM' _ hup (Or.inr rfl) hv _).mp hl, hω, hp⟩
        · rcases hc with ⟨hc, hω, hp⟩ | ⟨hc, hω, hp⟩ <;> refine ⟨?_, hω⟩ <;> rw [hsStep_loc_eq, hp]
          · exact (hsShuffleLoc_eq_of_mem_pair hM' _ hup (Or.inl rfl) hv h').mpr hc
          · exact (hsShuffleLoc_eq_of_mem_pair hM' _ hup (Or.inr rfl) hv h').mpr hc
      have h_enn : P (E ∩ A) = (1 / 2 : ℝ≥0∞) * P A := by
        rw [hset, measure_iUnion (f := C) (fun h₁ h₂ hne ↦ (hdisj_B h₁ h₂ hne).mono
            (Set.union_subset_union Set.inter_subset_right Set.inter_subset_right)
            (Set.union_subset_union Set.inter_subset_right Set.inter_subset_right))
          fun h' ↦ ((hmeas _ _ _ (MeasurableSet.singleton _)).inter (hle_fil _ (hBm u h'))).union
            ((hmeas _ _ _ (MeasurableSet.singleton _)).inter (hle_fil _ (hBm p h')))]
        have hterm (h') : P (C h') = (1 / 2 : ℝ≥0∞) * P (B u h' ∪ B p h') := by
          dsimp only [C]; rw [measure_union ((hB_disj u p h' h' (by simp [hne_up])).mono
              Set.inter_subset_right Set.inter_subset_right)
              ((hmeas _ _ _ (MeasurableSet.singleton _)).inter (hle_fil _ (hBm p h'))),
            measure_coin_succ_inter_eq hmeas hfair hind s(u, p) h' _ (hBm u h'),
            measure_coin_succ_inter_eq hmeas hfair hind s(u, p) h' _ (hBm p h'), ← mul_add,
            ← measure_union (hB_disj u p h' h' (by simp [hne_up])) (hle_fil _ (hBm p h'))]
        simp_rw [hterm, ENNReal.tsum_mul_left]; congr 1
        rw [← measure_iUnion hdisj_B fun h' ↦ (hle_fil _ (hBm u h')).union (hle_fil _ (hBm p h')),
          ← hA_eq]
      rw [hbm, Measure.real_def, h_enn, ENNReal.toReal_mul]; simp [Measure.real_def]
    · push Not at hv
      have hadj : ¬ M'.Adj u v :=
        fun h ↦ hv.2 ((matching_partner_exists_unique hM' hu).unique h hup)
      rw [balancingMatrix_of_ne_of_not_adj (Ne.symm hv.1) hadj, zero_mul, show E ∩ A = ∅ from
        Set.eq_empty_of_forall_notMem fun ω ⟨hl, hω⟩ ↦ by
          rw [Set.mem_ofPred_eq, hsStep_loc_eq] at hl; dsimp only at hl
          rcases hsMovePos_mem_pair hM' (X ω) (hAu hω) hup with hw | hw <;>
            [rw [hw, hsShuffleLoc_of_adj hM' _ hup] at hl;
             rw [hw, hsShuffleLoc_of_adj hM' _ hup.symm] at hl] <;>
            split_ifs at hl <;> first | exact hv.2 hl.symm | exact hv.1 hl.symm, measureReal_empty]
  · have h_step_u ω (hω : ω ∈ A) :
        (hsStep M' hM' (fun e h ↦ coins (t + 1) e h ω) (X ω)).loc i = u := by
      have hloc : (X ω).loc i = u := hAu hω
      simp only [hsStep_loc_eq, hsMovePos_of_not_mem hM' _ (hloc ▸ hu), hloc,
        hsShuffleLoc_of_not_mem hM' _ hu]
    by_cases hvu : v = u
    · subst v; rw [balancingMatrix_self_of_not_mem hu, one_mul]
      change P.real ({ω | (hsStep M' hM' (fun e h ↦ coins (t + 1) e h ω) (X ω)).loc i = u} ∩ A) =
        P.real A
      rw [Set.inter_eq_right.mpr fun ω hω ↦ h_step_u ω hω]
    · have hadj : ¬ M'.Adj u v := fun h ↦ hu ((Subgraph.mem_support M').mpr ⟨v, h⟩)
      rw [balancingMatrix_of_ne_of_not_adj (Ne.symm hvu) hadj, zero_mul, show E ∩ A = ∅ from
        Set.eq_empty_of_forall_notMem fun ω ⟨hl, hω⟩ ↦ hvu (hl.symm.trans (h_step_u ω hω)),
        measureReal_empty]

private lemma real_cond_eq_of_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hAm : MeasurableSet A) (hPA : P A ≠ 0) {c : ℝ}
    (h : P.real (B ∩ A) = c * P.real A) : (P[|A]).real B = c := by
  rw [Measure.real_def, cond_apply hAm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Set.inter_comm A B, ← Measure.real_def, ← Measure.real_def, h]
  have hPA_r : P.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hPA, measure_ne_top P A⟩
  field_simp [hPA_r]

/-- One-step conditional probability `P[loc i = v | A] = balancingMatrix M' u v`. -/
theorem hsStep_loc_prob {V T Ω : Type*} [Finite V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M' : Subgraph G) (hM' : M'.IsMatching)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t : ℕ} {X : Ω → TokenConfig V T}
    (hX : ∀ cfg, MeasurableSet[coinFiltration coins t] {ω | X ω = cfg})
    {u : V} (v : V) (i : T) {A : Set Ω} (hA : MeasurableSet[coinFiltration coins t] A)
    (hAu : A ⊆ {ω | (X ω).loc i = u}) (hPA : P A ≠ 0) :
    (P[|A]).real {ω | (hsStep M' hM' (fun e h ↦ coins (t + 1) e h ω) (X ω)).loc i = v} =
      balancingMatrix M' u v :=
  real_cond_eq_of_inter (coinFiltration_le hmeas t _ hA) hPA
    (prob_hsStep_loc_inter M' hM' hmeas hfair hind hX v i hA hAu)

/-- Single-token random walk transition identity (Lemma 20, `Camera-Ready-arXiv-long.tex:2353-2361`,
part 2). -/
theorem prob_hsRun_loc_eq_matrixProd {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (u v : V) (i : T) {A : Set Ω}
    (hA : MeasurableSet[coinFiltration coins t₁] A)
    (hAu : A ⊆ {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i = u}) :
    P.real ({ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i = v} ∩ A) =
      matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ u v * P.real A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction k generalizing v with
  | zero =>
    simp only [Nat.add_zero, matrixProd_of_lt _ (Nat.lt_succ_self t₁)]
    by_cases huv : u = v
    · subst v; rw [Matrix.one_apply_eq, one_mul, Set.inter_eq_right.mpr hAu]
    · rw [Matrix.one_apply_ne huv, zero_mul, show {ω | (hsRun M hM (fun s e h ↦ coins s e h ω)
        cfg₀ t₁).loc i = v} ∩ A = ∅ from Set.eq_empty_of_forall_notMem fun ω ⟨h1, h2⟩ ↦
        huv ((hAu h2).symm.trans h1), measureReal_empty]
  | succ k ih =>
    let Aw (w : V) : Set Ω :=
      {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (t₁ + k)).loc i = w} ∩ A
    have hAw_m (w) : MeasurableSet[coinFiltration coins (t₁ + k)] (Aw w) :=
      (measurableSet_hsRun_loc M hM coins cfg₀ _ i w).inter
        (coinFiltration_mono coins (Nat.le_add_right t₁ k) _ hA)
    have h_union :
        {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (t₁ + k + 1)).loc i = v} ∩ A =
        ⋃ w : V, {ω | (hsStep (M (t₁ + k + 1)) (hM (t₁ + k + 1))
          (fun e h ↦ coins (t₁ + k + 1) e h ω)
          (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (t₁ + k))).loc i = v} ∩ Aw w := by
      ext ω; simp [Aw, hsRun_succ]
    have hm_w (w : V) : MeasurableSet
        ({ω | (hsStep (M (t₁ + k + 1)) (hM (t₁ + k + 1)) (fun e h ↦ coins (t₁ + k + 1) e h ω)
          (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (t₁ + k))).loc i = v} ∩ Aw w) := by
      have hm1 := coinFiltration_le hmeas (t₁ + k + 1) _
        (measurableSet_hsRun_loc M hM coins cfg₀ _ i v)
      simp_rw [hsRun_succ] at hm1; exact hm1.inter (coinFiltration_le hmeas (t₁ + k) _ (hAw_m w))
    rw [← Nat.add_assoc, h_union, measureReal_iUnion_fintype (f := fun w ↦
        {ω | (hsStep (M (t₁ + k + 1)) (hM (t₁ + k + 1)) (fun e h ↦ coins (t₁ + k + 1) e h ω)
          (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (t₁ + k))).loc i = v} ∩ Aw w)
      (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.1.symm.trans h2.2.1))
      hm_w (fun _ ↦ measure_ne_top P _)]
    have hterm (w : V) : P.real ({ω | (hsStep (M (t₁ + k + 1)) (hM (t₁ + k + 1))
          (fun e h ↦ coins (t₁ + k + 1) e h ω) (hsRun M hM (fun s e h ↦ coins s e h ω)
          cfg₀ (t₁ + k))).loc i = v} ∩ Aw w) =
        balancingMatrix (M (t₁ + k + 1)) w v *
          (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) (t₁ + k) u w * P.real A) := by
      rw [prob_hsStep_loc_inter (M (t₁ + k + 1)) (hM (t₁ + k + 1)) hmeas hfair hind
        (fun c ↦ measurableSet_coinFiltration_hsRun M hM coins cfg₀ (t₁ + k) c)
        v i (hAw_m w) Set.inter_subset_left, ih w]
    simp_rw [hterm]; rw [matrixProd_succ_right _ (by omega : t₁ + 1 ≤ t₁ + k + 1),
      Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ ↦ by ring

/-- Single-token random walk formula starting from round `t₁ = 0`. -/
theorem prob_hsRun_loc_eq_matrixProd_zero {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    (t₂ : ℕ) (v : V) (i : T) :
    P.real {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i = v} =
      matrixProd (fun s ↦ balancingMatrix (M s)) 1 t₂ (cfg₀.loc i) v := by
  simpa [probReal_univ] using prob_hsRun_loc_eq_matrixProd M hM coins cfg₀ hmeas hfair hind
    (Nat.zero_le t₂) (cfg₀.loc i) v i MeasurableSet.univ (fun _ _ ↦ by simp [hsRun_zero])

/-- Single-token random walk formula conditioned on `(W^{(t₁)}, H^{(t₁)}) = (w₁, h₁)`. -/
theorem prob_hsRun_loc_eq_matrixProd_cond {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (w₁ : T → V) (h₁ : T → ℕ) (v : V) (i : T)
    (hpos : P {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁ ∧
      (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).height = h₁} ≠ 0) :
    (P[|{ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁ ∧
        (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).height = h₁}]).real
      {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i = v} =
      matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ i) v := by
  have hA : MeasurableSet[coinFiltration coins t₁]
      {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁ ∧
        (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).height = h₁} := by
    rw [show {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁ ∧
        (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).height = h₁} =
        {ω | hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁ = ⟨w₁, h₁⟩} by
      ext ω; simp [TokenConfig.ext_iff]]
    exact measurableSet_coinFiltration_hsRun M hM coins cfg₀ t₁ ⟨w₁, h₁⟩
  exact real_cond_eq_of_inter (coinFiltration_le hmeas t₁ _ hA) hpos
    (prob_hsRun_loc_eq_matrixProd M hM coins cfg₀ hmeas hfair hind ht (w₁ i) v i hA
      fun _ hω ↦ congrFun hω.1 i)

/-- Single-token random walk formula conditioned on `(W_i^{(t₁)}, H_i^{(t₁)}) = (u, h₁)`. -/
theorem prob_hsRun_loc_eq_matrixProd_cond_token {V T Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (u : V) (h₁ : ℕ) (v : V) (i : T)
    (hpos : P {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i = u ∧
      (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).height i = h₁} ≠ 0) :
    (P[|{ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i = u ∧
        (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).height i = h₁}]).real
      {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i = v} =
      matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ u v := by
  have hA₂ : MeasurableSet[coinFiltration coins t₁]
      {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).height i = h₁} := by
    classical
    have : Countable (TokenConfig V T) := countable_tokenConfig
    rw [show {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).height i = h₁} =
      ⋃ c : {c : TokenConfig V T // c.height i = h₁},
        {ω | hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁ = c.1} by ext; simp]
    exact MeasurableSet.iUnion fun c ↦ measurableSet_coinFiltration_hsRun M hM coins cfg₀ t₁ c.1
  have hA := (measurableSet_hsRun_loc M hM coins cfg₀ t₁ i u).inter hA₂
  exact real_cond_eq_of_inter (coinFiltration_le hmeas t₁ _ hA) hpos
    (prob_hsRun_loc_eq_matrixProd M hM coins cfg₀ hmeas hfair hind ht u v i hA fun _ hω ↦ hω.1)

end SingleTokenRandomWalk

end Papers.arxiv_2510_15473
