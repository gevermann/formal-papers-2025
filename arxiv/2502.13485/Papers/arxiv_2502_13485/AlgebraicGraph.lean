module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Li, Weichan Liu, Bjarne Schülke,
   Wanting Sun, "Infinitely many accumulation points of codegree Turán densities",
   arXiv:2502.13485v3, https://arxiv.org/abs/2502.13485v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2502_13485.Defs
public import Papers.arxiv_2502_13485.CodegreeTuran

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Zycle-Freeness and Minimum Codegree of `𝔽_p^{(k)}(n)`

This module establishes the zycle-freeness, sharp minimum codegree, and positive density lower
bound properties of the algebraic `k`-uniform hypergraphs `fpHypergraph k p n` (`𝔽_p^{(k)}(n)`):

1. **Zycle-freeness** (`not_zycle_embeds_fpHypergraph`): for `3 ≤ k`, `2 ≤ l`, and any prime
   `p > (k - 1) ^ l + 1`, the `k`-uniform zycle `zycle k l` does not embed into
   `fpHypergraph k p n`. The proof tracks a 3-state cyclic machine over `ZMod p` (all-zero slice,
   one-`1`/rest-`0` slice, and generic slice) forcing `(-(k - 1)) ^ l ≡ 1 (mod p)`.
2. **Sharp minimum codegree** (`le_minCodegree_fpHypergraph`, `minCodegree_fpHypergraph_eq`): for
   `3 ≤ k`, prime `p > k`, and `p ∣ n`, every `(k - 1)`-subset has codegree at least
   `n / p - (k - 2)`, with equality whenever `(k - 2) * p ≤ n`.
3. **Minimum codegree counterexample and sharp bound**: `lem_Fpprop_codegree_disproof` and
   `lem_Fpprop_concrete_counterexample` refute the paper's literal claim
   `δ(𝔽_p^{(k)}(n)) = n / p`, while `lem_Fpprop` provides the sharp bound and
   `one_div_le_singleCodegreeTuranDensity_zycle` / `singleCodegreeTuranDensity_zycle_pos` deduce
   `1 / p ≤ γ(Z_l^{(k)})` and `0 < γ(Z_l^{(k)})`.

## Main declarations

- `Papers.arxiv_2502_13485.not_zycle_embeds_fpHypergraph`
- `Papers.arxiv_2502_13485.le_minCodegree_fpHypergraph`
- `Papers.arxiv_2502_13485.minCodegree_fpHypergraph_eq`
- `Papers.arxiv_2502_13485.lem_Fpprop_codegree_disproof`
- `Papers.arxiv_2502_13485.lem_Fpprop_concrete_counterexample`
- `Papers.arxiv_2502_13485.lem_Fpprop`
- `Papers.arxiv_2502_13485.one_div_le_singleCodegreeTuranDensity_zycle`
- `Papers.arxiv_2502_13485.singleCodegreeTuranDensity_zycle_pos`

## Source correspondence

All references below refer to `main.tex`
(`arXiv:2502.13485v3`, 2026-02-03):

- Lemma 2.5 (`main.tex:698-700`, citing Lemma 2.4 and Display (2.4) of Piga–Schülke):
  - Zycle-freeness `Z_ℓ^{(k)} ⊈ 𝔽_p^{(k)}(n)`: `not_zycle_embeds_fpHypergraph`.
  - Sharp minimum codegree `δ(𝔽_p^{(k)}(n)) = n / p - (k - 2)`: `le_minCodegree_fpHypergraph`,
    `minCodegree_fpHypergraph_eq`, `lem_Fpprop`.
  - Positive codegree Turán density `0 < γ(Z_ℓ^{(k)})`:
    `one_div_le_singleCodegreeTuranDensity_zycle`, `singleCodegreeTuranDensity_zycle_pos`.

## Notes on Lemma 2.5

Lemma 2.5 (`main.tex:698-700`) states `δ(𝔽_p^{(k)}(n)) = n / p` for every prime `p ≥ p₀` and `n`
with `p ∣ n`. However, a `(k - 1)`-subset `S` whose label sum `s = ∑_{v ∈ S} 𝔣(v)` is nonzero
(for example, `k - 2` vertices of label `1` and one vertex of label `-(k - 1)`) cannot be
extended by any vertex already in `S ∩ V_{-s}`, reducing its codegree by up to `k - 2`. Thus the
exact minimum codegree for `(k - 2) * p ≤ n` is `n / p - (k - 2)` (`minCodegree_fpHypergraph_eq`),
refuting the literal equality (`lem_Fpprop_codegree_disproof`,
`lem_Fpprop_concrete_counterexample`). The sharp lower bound `n / p - (k - 2)`
(`le_minCodegree_fpHypergraph`, `lem_Fpprop`) suffices for every downstream application in the
paper.
-/

public section

namespace Papers.arxiv_2502_13485

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Zycle-freeness of `fpHypergraph k p n` -/

section ZycleFreeness

private lemma zycleSucc_surj {l : ℕ} (hl : 2 ≤ l) (i : Fin l) :
    ∃ j : Fin l, zycleSucc j = i := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · refine ⟨⟨l - 1, by omega⟩, Fin.ext ?_⟩
    rw [val_zycleSucc]
    have hadd : l - 1 + 1 = l := by omega
    rw [hadd, Nat.mod_self, hi0]
  · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
    rw [val_zycleSucc]
    have hadd : i.val - 1 + 1 = i.val := by omega
    rw [hadd, Nat.mod_eq_of_lt i.isLt]

private lemma val_zycleSucc_iterate {l : ℕ} (i : Fin l) (t : ℕ) :
    (zycleSucc^[t] i).val = (i.val + t) % l := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
      rw [Function.iterate_succ_apply', val_zycleSucc, ih, Nat.mod_add_mod, add_assoc]

private lemma zycleSucc_iterate_self {l : ℕ} (i : Fin l) :
    zycleSucc^[l] i = i := by
  apply Fin.ext
  rw [val_zycleSucc_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma k_lt_of_pow_add_one_lt {k l p : ℕ} (hk : 3 ≤ k) (hl : 2 ≤ l)
    (hp_gt : (k - 1) ^ l + 1 < p) : k < p := by
  have hk2 : 2 ≤ k - 1 := by omega
  have hpow : 2 * (k - 1) ≤ (k - 1) ^ l := by
    calc 2 * (k - 1) ≤ (k - 1) * (k - 1) := Nat.mul_le_mul_right _ hk2
      _ = (k - 1) ^ 2 := (sq (k - 1)).symm
      _ ≤ (k - 1) ^ l := Nat.pow_le_pow_right (by omega) hl
  omega

/-- For `3 ≤ k`, `2 ≤ l`, and any prime `p > (k - 1) ^ l + 1`, the `k`-uniform zycle `zycle k l`
does not embed into `fpHypergraph k p n`. -/
theorem not_zycle_embeds_fpHypergraph {k l p n : ℕ} (hk : 3 ≤ k) (hl : 2 ≤ l)
    (hp_prime : Nat.Prime p) (hp_gt : (k - 1) ^ l + 1 < p) :
    ¬ (zycle k l).Embeds (fpHypergraph k p n) := by
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hkp : k < p := k_lt_of_pow_add_one_lt hk hl hp_gt
  have hk1_ne : ((k - 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ k - 1 := (ZMod.natCast_eq_zero_iff (k - 1) p).mp h
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let S : Fin l → Finset (Fin n) :=
    fun i ↦ (univ : Finset (Fin (k - 1))).image fun j ↦ f (i, j)
  let x : Fin l → ZMod p := fun i ↦ ∑ v ∈ S i, fpLabel p v
  let isZero : Fin l → Prop := fun i ↦ ∀ v ∈ S i, fpLabel p v = 0
  let isAlmostZero : Fin l → Prop :=
    fun i ↦ ∃ u ∈ S i, fpLabel p u = 1 ∧ ∀ v ∈ S i, v ≠ u → fpLabel p v = 0
  have hScard : ∀ i : Fin l, #(S i) = k - 1 := fun i ↦ by
    have hinj : Function.Injective (fun j : Fin (k - 1) ↦ f (i, j)) :=
      fun _ _ h ↦ (Prod.mk.inj (hfinj h)).2
    rw [Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hnotMem : ∀ (i : Fin l) {w : Fin n}, w ∈ S (zycleSucc i) → w ∉ S i := by
    intro i w hw_succ hw_i
    rcases mem_image.mp hw_succ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp hw_i with ⟨j₂, _, hEq⟩
    exact zycleSucc_ne_self hl i (Prod.mk.inj (hfinj hEq)).1.symm
  have hedge : ∀ (i : Fin l) {w : Fin n}, w ∈ S (zycleSucc i) →
      insert w (S i) ∈ (fpHypergraph k p n).edges := by
    intro i w hw
    rcases mem_image.mp hw with ⟨j₀, _, rfl⟩
    have himg : (zycleEdge k l i j₀).image f = insert (f (zycleSucc i, j₀)) (S i) := by
      rw [zycleEdge_def, image_insert, image_image]
      rfl
    rw [← himg]
    exact (isHom_iff.mp hfhom) (zycleEdge k l i j₀) (zycleEdge_mem_edges (by omega) hl i j₀)
  have hA_step : ∀ {i : Fin l}, isZero i → ∀ w ∈ S (zycleSucc i), fpLabel p w = 1 := by
    intro i hi w hw
    have he := hedge i hw
    have hcard : #(insert w (S i)) = k := by
      rw [card_insert_of_notMem (hnotMem i hw), hScard i]
      omega
    rcases (mem_edges_fpHypergraph_iff.mp he).2 with ⟨hsum, hex⟩ | htype2
    · have hxi0 : x i = 0 := sum_eq_zero hi
      have hpw : fpLabel p w = 0 := by
        rw [sum_insert (hnotMem i hw)] at hsum
        change fpLabel p w + x i = 0 at hsum
        simpa [hxi0] using hsum
      rcases hex with ⟨v, hv, hvne⟩
      rcases mem_insert.mp hv with rfl | hvS
      · exact absurd hpw hvne
      · exact absurd (hi v hvS) hvne
    · rw [fpHypergraph_type_two_iff (by omega) hp_prime.two_le hcard] at htype2
      rcases htype2 with ⟨u, hu, hu1, _⟩
      rcases mem_insert.mp hu with rfl | huS
      · exact hu1
      · exact absurd ((hi u huS).symm.trans hu1) zero_ne_one
  have hA_out : ∀ {i : Fin l}, isZero i →
      ¬ isZero (zycleSucc i) ∧ ¬ isAlmostZero (zycleSucc i) ∧
        x (zycleSucc i) = ((k - 1 : ℕ) : ZMod p) := by
    intro i hi
    have hw_all := hA_step hi
    have hne : (S (zycleSucc i)).Nonempty := card_pos.mp (by rw [hScard]; omega)
    have hnot0 : ¬ isZero (zycleSucc i) := by
      intro h0
      rcases hne with ⟨w, hw⟩
      exact one_ne_zero ((hw_all w hw).symm.trans (h0 w hw))
    have hnot1 : ¬ isAlmostZero (zycleSucc i) := by
      rintro ⟨u, hu, _, hrest⟩
      have her_pos : 0 < #((S (zycleSucc i)).erase u) := by
        rw [card_erase_of_mem hu, hScard]
        omega
      rcases card_pos.mp her_pos with ⟨v, hv⟩
      have hv_mem := mem_of_mem_erase hv
      have hv_ne := ne_of_mem_erase hv
      exact one_ne_zero ((hw_all v hv_mem).symm.trans (hrest v hv_mem hv_ne))
    have hx : x (zycleSucc i) = ((k - 1 : ℕ) : ZMod p) := by
      dsimp only [x]
      rw [sum_congr rfl hw_all, sum_const, hScard, nsmul_eq_mul, mul_one]
    exact ⟨hnot0, hnot1, hx⟩
  have hB_step : ∀ {i : Fin l}, isAlmostZero i → ¬ isAlmostZero (zycleSucc i) := by
    rintro i ⟨u, hu, hu1, hrest⟩ ⟨w, hw, hw1, _⟩
    have hxi1 : x i = 1 := by
      dsimp only [x]
      rw [← add_sum_erase (S i) (fpLabel p) hu, hu1,
        sum_eq_zero fun v hv ↦ hrest v (mem_of_mem_erase hv) (ne_of_mem_erase hv), add_zero]
    have he := hedge i hw
    have hcard : #(insert w (S i)) = k := by
      rw [card_insert_of_notMem (hnotMem i hw), hScard i]
      omega
    rcases (mem_edges_fpHypergraph_iff.mp he).2 with ⟨hsum, _⟩ | htype2
    · rw [sum_insert (hnotMem i hw)] at hsum
      change fpLabel p w + x i = 0 at hsum
      rw [hw1, hxi1] at hsum
      exact h2_ne (by simpa [one_add_one_eq_two] using hsum)
    · rw [fpHypergraph_type_two_iff (by omega) hp_prime.two_le hcard] at htype2
      rcases htype2 with ⟨u', hu', hu'1, hrest'⟩
      have huu' : u = u' := by
        by_contra hne
        exact one_ne_zero (hu1.symm.trans (hrest' u (mem_insert_of_mem hu) hne))
      have hwu' : w ≠ u' := fun h ↦ hnotMem i hw (by rw [h, ← huu']; exact hu)
      exact one_ne_zero (hw1.symm.trans (hrest' w (mem_insert_self w (S i)) hwu'))
  have hC_step : ∀ {i : Fin l}, ¬ isZero i → ¬ isAlmostZero i →
      (∀ w ∈ S (zycleSucc i), fpLabel p w = -x i) ∧
        ¬ isAlmostZero (zycleSucc i) ∧
        x (zycleSucc i) = -((k - 1 : ℕ) : ZMod p) * x i := by
    intro i h0 h1
    have hconst : ∀ w ∈ S (zycleSucc i), fpLabel p w = -x i := by
      intro w hw
      have he := hedge i hw
      have hcard : #(insert w (S i)) = k := by
        rw [card_insert_of_notMem (hnotMem i hw), hScard i]
        omega
      rcases (mem_edges_fpHypergraph_iff.mp he).2 with ⟨hsum, _⟩ | htype2
      · rw [sum_insert (hnotMem i hw)] at hsum
        change fpLabel p w + x i = 0 at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      · rw [fpHypergraph_type_two_iff (by omega) hp_prime.two_le hcard] at htype2
        rcases htype2 with ⟨u, hu, hu1, hrest⟩
        rcases mem_insert.mp hu with rfl | huS
        · exact absurd (fun v hv ↦ hrest v (mem_insert_of_mem hv)
            (fun h ↦ hnotMem i hw (h ▸ hv))) h0
        · exact absurd ⟨u, huS, hu1, fun v hv hvu ↦
            hrest v (mem_insert_of_mem hv) hvu⟩ h1
    have hnot1 : ¬ isAlmostZero (zycleSucc i) := by
      rintro ⟨u, hu, hu1, hrest⟩
      have her_pos : 0 < #((S (zycleSucc i)).erase u) := by
        rw [card_erase_of_mem hu, hScard]
        omega
      rcases card_pos.mp her_pos with ⟨v, hv⟩
      have hv_mem := mem_of_mem_erase hv
      have hv_ne := ne_of_mem_erase hv
      have h1_eq : (1 : ZMod p) = -x i := hu1.symm.trans (hconst u hu)
      have h0_eq : (0 : ZMod p) = -x i := (hrest v hv_mem hv_ne).symm.trans (hconst v hv_mem)
      exact one_ne_zero (h1_eq.trans h0_eq.symm)
    have hx : x (zycleSucc i) = -((k - 1 : ℕ) : ZMod p) * x i := by
      dsimp only [x]
      rw [sum_congr rfl hconst, sum_const, hScard, nsmul_eq_mul]
      ring
    exact ⟨hconst, hnot1, hx⟩
  have hnotB : ∀ i : Fin l, ¬ isAlmostZero i := by
    intro i
    rcases zycleSucc_surj hl i with ⟨j, rfl⟩
    by_cases hj0 : isZero j
    · exact (hA_out hj0).2.1
    · by_cases hj1 : isAlmostZero j
      · exact hB_step hj1
      · exact (hC_step hj0 hj1).2.1
  have hnotA : ∀ i : Fin l, ¬ isZero i := by
    intro i₀ hi₀
    have hstep : ∀ t : ℕ, 1 ≤ t → ¬ isZero (zycleSucc^[t] i₀) ∧ x (zycleSucc^[t] i₀) ≠ 0 := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
          rcases Nat.eq_zero_or_pos t with rfl | htpos
          · rw [Function.iterate_one]
            rcases hA_out hi₀ with ⟨hnot0, _, hx⟩
            exact ⟨hnot0, hx ▸ hk1_ne⟩
          · obtain ⟨ih0, ihx⟩ := ih (by omega)
            have hC := hC_step ih0 (hnotB (zycleSucc^[t] i₀))
            rw [Function.iterate_succ_apply']
            have hx_ne : x (zycleSucc (zycleSucc^[t] i₀)) ≠ 0 := by
              rw [hC.2.2]
              exact mul_ne_zero (neg_ne_zero.mpr hk1_ne) ihx
            have h0_ne : ¬ isZero (zycleSucc (zycleSucc^[t] i₀)) := by
              intro h0
              exact hx_ne (sum_eq_zero h0)
            exact ⟨h0_ne, hx_ne⟩
    have hbad := (hstep l (by omega)).1
    rw [zycleSucc_iterate_self] at hbad
    exact hbad hi₀
  let i₀ : Fin l := ⟨0, by omega⟩
  have hx₀_ne : x i₀ ≠ 0 := by
    rcases zycleSucc_surj hl i₀ with ⟨j, hj⟩
    have hCj := hC_step (hnotA j) (hnotB j)
    have hneg_ne : -x j ≠ 0 := by
      intro h0
      apply hnotA i₀
      intro w hw
      rw [← hj] at hw
      rw [hCj.1 w hw, h0]
    rw [← hj, hCj.2.2, show -((k - 1 : ℕ) : ZMod p) * x j =
      ((k - 1 : ℕ) : ZMod p) * (-x j) by ring]
    exact mul_ne_zero hk1_ne hneg_ne
  have hpow_x : ∀ t : ℕ, x (zycleSucc^[t] i₀) = (-((k - 1 : ℕ) : ZMod p)) ^ t * x i₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        have hC := hC_step (hnotA (zycleSucc^[t] i₀)) (hnotB (zycleSucc^[t] i₀))
        rw [Function.iterate_succ_apply', hC.2.2, ih, pow_succ']
        ring
  have hfix : (-((k - 1 : ℕ) : ZMod p)) ^ l * x i₀ = x i₀ := by
    have h := hpow_x l
    rw [zycleSucc_iterate_self] at h
    exact h.symm
  have hpow_one : (-((k - 1 : ℕ) : ZMod p)) ^ l = 1 :=
    mul_right_cancel₀ hx₀_ne (by simpa only [one_mul] using hfix)
  have hcast : ((((-(k - 1 : ℤ)) ^ l - 1 : ℤ) : ZMod p)) = 0 := by
    push_cast
    rw [show -((k : ZMod p) - 1) = -((k - 1 : ℕ) : ZMod p) by
      rw [Nat.cast_sub (by omega), Nat.cast_one]]
    rw [hpow_one, sub_self]
  have hdvd : (p : ℤ) ∣ (-(k - 1 : ℤ)) ^ l - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  have hne0 : (-(k - 1 : ℤ)) ^ l - 1 ≠ 0 := by
    intro hzero
    have heq1 : (-(k - 1 : ℤ)) ^ l = 1 := sub_eq_zero.mp hzero
    have hnat : ((-(k - 1 : ℤ)) ^ l).natAbs = (1 : ℤ).natAbs := congrArg Int.natAbs heq1
    rw [Int.natAbs_pow, Int.natAbs_neg] at hnat
    have hk1_nat : ((k - 1 : ℤ)).natAbs = k - 1 := by omega
    rw [hk1_nat] at hnat
    change (k - 1) ^ l = 1 at hnat
    have hpow4 : 4 ≤ (k - 1) ^ l := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (k - 1) ^ l := Nat.pow_le_pow_right (by omega) hl
    omega
  have hle_abs : p ≤ ((-(k - 1 : ℤ)) ^ l - 1).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp hdvd)
  have hbound : ((-(k - 1 : ℤ)) ^ l - 1).natAbs ≤ (k - 1) ^ l + 1 := by
    calc ((-(k - 1 : ℤ)) ^ l - 1).natAbs
        ≤ ((-(k - 1 : ℤ)) ^ l).natAbs + (1 : ℤ).natAbs := Int.natAbs_sub_le _ _
      _ = (k - 1) ^ l + 1 := by
          rw [Int.natAbs_pow, Int.natAbs_neg]
          have hk1_nat : ((k - 1 : ℤ)).natAbs = k - 1 := by omega
          rw [hk1_nat]
          rfl
  omega

end ZycleFreeness

/-! ### Minimum codegree of `fpHypergraph k p n` -/

section MinCodegreeFp

private lemma card_sdiff_fpPart_inter_ge {p n k : ℕ} (hp_prime : Nat.Prime p) (hdvd : p ∣ n)
    (a : ZMod p) (S : Finset (Fin n)) (hinter : #(fpPart p n a ∩ S) ≤ k - 2) :
    n / p - (k - 2) ≤ #(fpPart p n a \ S) := by
  have hpart : #(fpPart p n a) = n / p := card_fpPart hp_prime.one_le hdvd a
  have hsum : #(fpPart p n a \ S) + #(fpPart p n a ∩ S) = #(fpPart p n a) :=
    card_sdiff_add_card_inter (fpPart p n a) S
  omega

/-- For `3 ≤ k`, prime `p > k`, and `p ∣ n`, every `(k - 1)`-subset in `fpHypergraph k p n` has
codegree at least `n / p - (k - 2)`. -/
theorem le_minCodegree_fpHypergraph {k p n : ℕ} (hk : 3 ≤ k) (hp_prime : Nat.Prime p)
    (hkp : k < p) (hdvd : p ∣ n) : n / p - (k - 2) ≤ minCodegree (fpHypergraph k p n) := by
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hpn : p ≤ n := Nat.le_of_dvd hn_pos hdvd
    have hcard_n : k - 1 ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    refine (le_minCodegree_iff hcard_n).mpr fun S hS ↦ ?_
    rw [← card_coneighborhood_eq_codegree (by omega) hS]
    let s : ZMod p := ∑ v ∈ S, fpLabel p v
    by_cases hAll0 : ∀ v ∈ S, fpLabel p v = 0
    · have hsub : fpPart p n 1 ⊆ coneighborhood (fpHypergraph k p n) S := by
        intro w hw
        rw [mem_coneighborhood_iff, mem_edges_fpHypergraph_iff]
        have hw1 : fpLabel p w = 1 := mem_fpPart_iff.mp hw
        have hwS : w ∉ S := fun hmem ↦ one_ne_zero (hw1.symm.trans (hAll0 w hmem))
        have hcard : #(insert w S) = k := by
          rw [card_insert_of_notMem hwS, hS]
          omega
        refine ⟨hcard, Or.inr ?_⟩
        rw [fpHypergraph_type_two_iff (by omega) hp_prime.two_le hcard]
        exact ⟨w, mem_insert_self w S, hw1, fun v hv hvw ↦
          hAll0 v ((mem_insert.mp hv).resolve_left hvw)⟩
      calc n / p - (k - 2)
          ≤ n / p := Nat.sub_le _ _
        _ = #(fpPart p n 1) := (card_fpPart hp_prime.one_le hdvd 1).symm
        _ ≤ #(coneighborhood (fpHypergraph k p n) S) := card_le_card hsub
    · by_cases hs0 : s = 0
      · have hex : ∃ v ∈ S, fpLabel p v ≠ 0 := by
          by_contra hnot
          push Not at hnot
          exact hAll0 hnot
        have hsub : fpPart p n 0 \ S ⊆ coneighborhood (fpHypergraph k p n) S := by
          intro w hw
          rcases mem_sdiff.mp hw with ⟨hw0, hwS⟩
          have hcard : #(insert w S) = k := by
            rw [card_insert_of_notMem hwS, hS]
            omega
          rw [mem_coneighborhood_iff, mem_edges_fpHypergraph_iff]
          refine ⟨hcard, Or.inl ⟨?_, ?_⟩⟩
          · rw [sum_insert hwS, mem_fpPart_iff.mp hw0, zero_add]
            exact hs0
          · rcases hex with ⟨v, hv, hvne⟩
            exact ⟨v, mem_insert_of_mem hv, hvne⟩
        have hinter_le : #(fpPart p n 0 ∩ S) ≤ k - 2 := by
          by_contra hgt
          have hinter_ge : k - 1 ≤ #(fpPart p n 0 ∩ S) := by
            by_cases hEq : #(fpPart p n 0 ∩ S) = k - 2
            · have hS_sdiff : #(S \ (fpPart p n 0 ∩ S)) = 1 := by
                rw [card_sdiff_of_subset inter_subset_right, hS, hEq]
                omega
              rcases card_eq_one.mp hS_sdiff with ⟨v₀, hv₀⟩
              have hv₀_S : v₀ ∈ S := (sdiff_subset (hv₀ ▸ mem_singleton_self v₀))
              have hv₀_not : v₀ ∉ fpPart p n 0 ∩ S :=
                (mem_sdiff.mp (hv₀ ▸ mem_singleton_self v₀)).2
              have hS_eq : S = insert v₀ (fpPart p n 0 ∩ S) := by
                rw [← singleton_union, ← hv₀, sdiff_union_of_subset inter_subset_right]
              have hv₀_sum : s = fpLabel p v₀ := by
                dsimp only [s]
                nth_rw 1 [hS_eq]
                rw [sum_insert hv₀_not, sum_eq_zero, add_zero]
                intro x hx
                exact mem_fpPart_iff.mp (mem_inter.mp hx).1
              have hv₀_eq0 : fpLabel p v₀ = 0 := hv₀_sum.symm.trans hs0
              exact absurd (mem_inter.mpr ⟨mem_fpPart_iff.mpr hv₀_eq0, hv₀_S⟩) hv₀_not
            · omega
          have hSsub : S ⊆ fpPart p n 0 := by
            have hEq : fpPart p n 0 ∩ S = S :=
              eq_of_subset_of_card_le inter_subset_right (by omega)
            rw [← hEq]
            exact inter_subset_left
          exact hAll0 fun v hv ↦ mem_fpPart_iff.mp (hSsub hv)
        exact (card_sdiff_fpPart_inter_ge hp_prime hdvd 0 S hinter_le).trans
          (card_le_card hsub)
      · have hsub : fpPart p n (-s) \ S ⊆ coneighborhood (fpHypergraph k p n) S := by
          intro w hw
          rcases mem_sdiff.mp hw with ⟨hws, hwS⟩
          have hw_lbl : fpLabel p w = -s := mem_fpPart_iff.mp hws
          have hcard : #(insert w S) = k := by
            rw [card_insert_of_notMem hwS, hS]
            omega
          rw [mem_coneighborhood_iff, mem_edges_fpHypergraph_iff]
          refine ⟨hcard, Or.inl ⟨?_, ?_⟩⟩
          · rw [sum_insert hwS, hw_lbl]
            exact neg_add_cancel s
          · exact ⟨w, mem_insert_self w S, hw_lbl.symm ▸ neg_ne_zero.mpr hs0⟩
        have hinter_le : #(fpPart p n (-s) ∩ S) ≤ k - 2 := by
          by_contra hgt
          have hSsub : S ⊆ fpPart p n (-s) := by
            have hEq : fpPart p n (-s) ∩ S = S :=
              eq_of_subset_of_card_le inter_subset_right (by omega)
            rw [← hEq]
            exact inter_subset_left
          have hs_eq : s = ((k - 1 : ℕ) : ZMod p) * (-s) := by
            calc s = ∑ v ∈ S, fpLabel p v := rfl
              _ = ∑ _v ∈ S, (-s) := sum_congr rfl fun v hv ↦ mem_fpPart_iff.mp (hSsub hv)
              _ = ((k - 1 : ℕ) : ZMod p) * (-s) := by rw [sum_const, hS, nsmul_eq_mul]
          have hks : (k : ZMod p) * s = 0 := by
            have h1 : (1 + ((k - 1 : ℕ) : ZMod p)) * s = 0 := by
              calc (1 + ((k - 1 : ℕ) : ZMod p)) * s
                  = s - ((k - 1 : ℕ) : ZMod p) * (-s) := by ring
                _ = s - s := by rw [← hs_eq]
                _ = 0 := sub_self s
            have hk_cast : 1 + ((k - 1 : ℕ) : ZMod p) = (k : ZMod p) := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
              ring
            rwa [hk_cast] at h1
          have hk_ne : (k : ZMod p) ≠ 0 := by
            intro h0
            have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
            have hle := Nat.le_of_dvd (by omega) hd
            omega
          exact hs0 ((mul_eq_zero.mp hks).resolve_left hk_ne)
        exact (card_sdiff_fpPart_inter_ge hp_prime hdvd (-s) S hinter_le).trans
          (card_le_card hsub)

/-- When `3 ≤ k`, `p` is prime with `k < p`, `p ∣ n`, and `(k - 2) * p ≤ n`, the minimum codegree
of `fpHypergraph k p n` equals `n / p - (k - 2)`. -/
theorem minCodegree_fpHypergraph_eq {k p n : ℕ} (hk : 3 ≤ k) (hp_prime : Nat.Prime p)
    (hkp : k < p) (hdvd : p ∣ n) (hn : (k - 2) * p ≤ n) :
    minCodegree (fpHypergraph k p n) = n / p - (k - 2) := by
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  refine le_antisymm ?_ (le_minCodegree_fpHypergraph hk hp_prime hkp hdvd)
  have hdiv_ge : k - 2 ≤ n / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr hn
  have hpart1 : #(fpPart p n 1) = n / p := card_fpPart hp_prime.one_le hdvd 1
  rcases exists_subset_card_eq (show k - 2 ≤ #(fpPart p n 1) by omega) with
    ⟨S₀, hS₀sub, hS₀card⟩
  let a : ZMod p := -((k - 1 : ℕ) : ZMod p)
  have ha0 : a ≠ 0 := by
    intro h0
    have hcast : ((k - 1 : ℕ) : ZMod p) = 0 := neg_eq_zero.mp h0
    have hd : p ∣ k - 1 := (ZMod.natCast_eq_zero_iff (k - 1) p).mp hcast
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have ha1 : a ≠ 1 := by
    intro h1
    have hcast : (k : ZMod p) = 0 := by
      have hsub : ((k - 1 : ℕ) : ZMod p) + 1 = 0 := by
        dsimp only [a] at h1
        linear_combination -h1
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at hsub
      exact hsub
    have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hcast
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have hparta_pos : 0 < #(fpPart p n a) := by
    rw [card_fpPart hp_prime.one_le hdvd a]
    omega
  rcases card_pos.mp hparta_pos with ⟨v₀, hv₀⟩
  have hv₀_lbl : fpLabel p v₀ = a := mem_fpPart_iff.mp hv₀
  have hv₀_not : v₀ ∉ S₀ := fun hmem ↦ ha1 (hv₀_lbl.symm.trans (mem_fpPart_iff.mp (hS₀sub hmem)))
  let S : Finset (Fin n) := insert v₀ S₀
  have hScard : #S = k - 1 := by
    rw [card_insert_of_notMem hv₀_not, hS₀card]
    omega
  have hSsum : ∑ x ∈ S, fpLabel p x = -1 := by
    dsimp only [S]
    rw [sum_insert hv₀_not, hv₀_lbl,
      sum_congr rfl fun x hx ↦ mem_fpPart_iff.mp (hS₀sub hx), sum_const, hS₀card,
      nsmul_eq_mul, mul_one]
    have hcast : ((k - 1 : ℕ) : ZMod p) = ((k - 2 : ℕ) : ZMod p) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat]
      ring
    dsimp only [a]
    rw [hcast]
    ring
  have hsub : coneighborhood (fpHypergraph k p n) S ⊆ fpPart p n 1 \ S₀ := by
    intro w hw
    have hwS : w ∉ S := fun hmem ↦ notMem_coneighborhood_of_mem hScard hmem hw
    have hwS₀ : w ∉ S₀ := fun hmem ↦ hwS (mem_insert_of_mem hmem)
    rw [mem_coneighborhood_iff, mem_edges_fpHypergraph_iff] at hw
    have hcard : #(insert w S) = k := by
      rw [card_insert_of_notMem hwS, hScard]
      omega
    rcases hw.2 with ⟨hsum, _⟩ | htype2
    · rw [sum_insert hwS, hSsum] at hsum
      have hw1 : fpLabel p w = 1 := by linear_combination hsum
      exact mem_sdiff.mpr ⟨mem_fpPart_iff.mpr hw1, hwS₀⟩
    · rw [fpHypergraph_type_two_iff (by omega) hp_prime.two_le hcard] at htype2
      rcases htype2 with ⟨u, _, hu1, hrest⟩
      by_cases hvu : v₀ = u
      · exact absurd (hv₀_lbl.symm.trans (hvu ▸ hu1)) ha1
      · exact absurd (hv₀_lbl.symm.trans (hrest v₀ (mem_insert_of_mem (mem_insert_self v₀ S₀))
          hvu)) ha0
  have hcon_le : #(coneighborhood (fpHypergraph k p n) S) ≤ n / p - (k - 2) := by
    calc #(coneighborhood (fpHypergraph k p n) S)
        ≤ #(fpPart p n 1 \ S₀) := card_le_card hsub
      _ = #(fpPart p n 1) - #S₀ := card_sdiff_of_subset hS₀sub
      _ = n / p - (k - 2) := by rw [hpart1, hS₀card]
  exact (minCodegree_le_codegree hScard).trans
    ((card_coneighborhood_eq_codegree (by omega) hScard).symm.trans_le hcon_le)

end MinCodegreeFp

/-! ### Counterexample, sharp bound, and positive density lower bound -/

section MainResults

/-- Disproof of the literal minimum-codegree claim `δ(𝔽_p^{(k)}(n)) = n / p`: for every
`k ≥ 3`, there is no threshold `p₀` such that `minCodegree (fpHypergraph k p n) = n / p` holds
for all primes `p ≥ p₀` and all positive multiples `n` of `p`. -/
theorem lem_Fpprop_codegree_disproof (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∃ p₀ : ℕ, ∀ p : ℕ, Nat.Prime p → p₀ ≤ p → ∀ n : ℕ, 0 < n → p ∣ n →
      minCodegree (fpHypergraph k p n) = n / p := by
  rintro ⟨p₀, hp₀⟩
  obtain ⟨p, hmp, hp_prime⟩ := Nat.exists_infinite_primes (max p₀ (k + 1))
  have hp₀p : p₀ ≤ p := (le_max_left _ _).trans hmp
  have hkp : k < p := by
    have hk1p : k + 1 ≤ p := (le_max_right _ _).trans hmp
    omega
  let n : ℕ := (k - 2) * p
  have hn_pos : 0 < n := Nat.mul_pos (by omega) hp_prime.pos
  have hdvd : p ∣ n := dvd_mul_left p (k - 2)
  have heq_actual := minCodegree_fpHypergraph_eq hk hp_prime hkp hdvd le_rfl
  have heq_claimed := hp₀ p hp_prime hp₀p n hn_pos hdvd
  have hdiv : n / p = k - 2 := Nat.mul_div_cancel (k - 2) hp_prime.pos
  rw [hdiv, Nat.sub_self] at heq_actual
  rw [hdiv, heq_actual] at heq_claimed
  omega

/-- Concrete counterexample to the literal equality `δ(𝔽_p^{(k)}(n)) = n / p` at `k = 3`,
`p = 5`, `n = 5`: `minCodegree (fpHypergraph 3 5 5) = 0 ≠ 5 / 5`. -/
theorem lem_Fpprop_concrete_counterexample :
    Nat.Prime 5 ∧ 5 ∣ 5 ∧ 0 < 5 ∧
      minCodegree (fpHypergraph 3 5 5) = 0 ∧
      minCodegree (fpHypergraph 3 5 5) ≠ 5 / 5 := by
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hmin : minCodegree (fpHypergraph 3 5 5) = 0 := by
    have heq := minCodegree_fpHypergraph_eq (k := 3) (p := 5) (n := 5)
      (by omega) hp5 (by omega) dvd_rfl (by omega)
    simpa using heq
  refine ⟨hp5, dvd_rfl, by omega, hmin, ?_⟩
  rw [hmin]
  norm_num

/-- Sharp repaired form of the algebraic hypergraph property: for every `k ≥ 3` and `l ≥ 2`, there
exists `p₀` such that for every prime `p ≥ p₀` and every `n` with `p ∣ n`, `zycle k l` does not
embed into `fpHypergraph k p n`, `n / p - (k - 2) ≤ minCodegree (fpHypergraph k p n)`, and
equality holds whenever `(k - 2) * p ≤ n`. -/
theorem lem_Fpprop {k l : ℕ} (hk : 3 ≤ k) (hl : 2 ≤ l) :
    ∃ p₀ : ℕ, ∀ p : ℕ, Nat.Prime p → p₀ ≤ p → ∀ n : ℕ, p ∣ n →
      ¬ (zycle k l).Embeds (fpHypergraph k p n) ∧
        n / p - (k - 2) ≤ minCodegree (fpHypergraph k p n) ∧
        ((k - 2) * p ≤ n → minCodegree (fpHypergraph k p n) = n / p - (k - 2)) := by
  refine ⟨(k - 1) ^ l + 2, fun p hp_prime hp_ge n hdvd ↦ ?_⟩
  have hp_gt : (k - 1) ^ l + 1 < p := by omega
  have hkp : k < p := k_lt_of_pow_add_one_lt hk hl hp_gt
  exact ⟨not_zycle_embeds_fpHypergraph hk hl hp_prime hp_gt,
    le_minCodegree_fpHypergraph hk hp_prime hkp hdvd,
    fun hn ↦ minCodegree_fpHypergraph_eq hk hp_prime hkp hdvd hn⟩

/-- For `3 ≤ k`, `2 ≤ l`, and any prime `p > (k - 1) ^ l + 1`, the codegree Turán density of the
`k`-uniform zycle `zycle k l` is at least `1 / p`. -/
theorem one_div_le_singleCodegreeTuranDensity_zycle {k l p : ℕ} (hk : 3 ≤ k) (hl : 2 ≤ l)
    (hp_prime : Nat.Prime p) (hp_gt : (k - 1) ^ l + 1 < p) :
    1 / (p : ℝ) ≤ singleCodegreeTuranDensity (zycle k l) := by
  have hkp : k < p := k_lt_of_pow_add_one_lt hk hl hp_gt
  have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices hsub : 1 / (p : ℝ) - ε ≤ singleCodegreeTuranDensity (zycle k l) by linarith
  rw [singleCodegreeTuranDensity_def]
  refine le_codegreeTuranDensity_of_frequently_ge (by omega) fun N ↦ ?_
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (((k - 2 : ℕ) : ℝ) / (ε * (p : ℝ)))
  let m : ℕ := max (max N (k - 2)) m₀
  have hmN : N ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hmk : k - 2 ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hmm₀ : m₀ ≤ m := le_max_right _ _
  let n : ℕ := m * p
  have hn_card : N ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hmN.trans (Nat.le_mul_of_pos_right m hp_prime.pos)
  have hfree : (fpHypergraph k p n).IsFree (singletonFamily (zycle k l)) :=
    isFree_singletonFamily_iff.mpr (not_zycle_embeds_fpHypergraph hk hl hp_prime hp_gt)
  have hmin_nat : m - (k - 2) ≤ minCodegree (fpHypergraph k p n) := by
    have hdiv : n / p = m := Nat.mul_div_cancel m hp_prime.pos
    simpa only [n, hdiv] using le_minCodegree_fpHypergraph hk hp_prime hkp (dvd_mul_left p m)
  have hmin_real : (1 / (p : ℝ) - ε) * (Fintype.card (Fin n) : ℝ) ≤
      (minCodegree (fpHypergraph k p n) : ℝ) := by
    have hcast_min : (m : ℝ) - ((k - 2 : ℕ) : ℝ) ≤ (minCodegree (fpHypergraph k p n) : ℝ) := by
      have hsub_cast : ((m - (k - 2) : ℕ) : ℝ) = (m : ℝ) - ((k - 2 : ℕ) : ℝ) :=
        Nat.cast_sub hmk
      rw [← hsub_cast]
      exact_mod_cast hmin_nat
    have hεp_pos : 0 < ε * (p : ℝ) := mul_pos hε hp_posR
    have hlt_m : ((k - 2 : ℕ) : ℝ) / (ε * (p : ℝ)) < (m : ℝ) :=
      hm₀.trans_le (by exact_mod_cast hmm₀)
    have hk2_lt : ((k - 2 : ℕ) : ℝ) < ε * (p : ℝ) * (m : ℝ) := by
      have h1 := (div_lt_iff₀ hεp_pos).mp hlt_m
      linarith
    have hprod : (1 / (p : ℝ) - ε) * (Fintype.card (Fin n) : ℝ) =
        (m : ℝ) - ε * (p : ℝ) * (m : ℝ) := by
      rw [Fintype.card_fin]
      dsimp only [n]
      rw [Nat.cast_mul]
      have hp0 : (p : ℝ) ≠ 0 := hp_posR.ne'
      field_simp [hp0]
    rw [hprod]
    linarith
  exact ⟨Fin n, inferInstance, inferInstance, fpHypergraph k p n, hn_card, hfree, hmin_real⟩

/-- For every `k ≥ 3` and `l ≥ 2`, the codegree Turán density of the `k`-uniform zycle
`zycle k l` is strictly positive. -/
theorem singleCodegreeTuranDensity_zycle_pos {k l : ℕ} (hk : 3 ≤ k) (hl : 2 ≤ l) :
    0 < singleCodegreeTuranDensity (zycle k l) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((k - 1) ^ l + 2)
  have hp_gt : (k - 1) ^ l + 1 < p := by omega
  have hinv_pos : (0 : ℝ) < 1 / (p : ℝ) := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    positivity
  exact hinv_pos.trans_le (one_div_le_singleCodegreeTuranDensity_zycle hk hl hp_prime hp_gt)

end MainResults

end Papers.arxiv_2502_13485
