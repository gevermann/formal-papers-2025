module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.SyntacticMonoid
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import Papers.arxiv_2509_24024.CircuitProjections
public import Papers.arxiv_2509_24024.UHATLogic

import CslibFrontier.Computability.Circuit.SignatureHom
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FunProp
import Papers.arxiv_2509_24024.KampAndSolvable

/-!
# Straubing's Theorem and Corollary 1 (`REG ∩ AC⁰ ⊆ FO[Mod] ⊆ UHAT`)

This module proves **Corollary 1** (`main.tex:579-592`): every regular language in `AC⁰` is
definable in `FO[Mod]` (Straubing's theorem, Barrington–Compton–Straubing–Thérien 1992) and hence
recognized by strict-future-masked rightmost UHAT with finite-image PEs and by unmasked UHAT with
PEs.

## Main results

- `regular_inter_AC0_subset_foModDefinable`: Straubing's theorem (`REG ∩ AC⁰ ⊆ FO[Mod]`).
- `regular_inter_AC0_subset_rightMaskedUHAT_finitePE`, `regular_inter_AC0_subset_uhat_PE`:
  **Corollary 1** (`main.tex:579-592`).
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString FirstOrder FirstOrder.Language

/-! ### Part 1: Straubing's aperiodicity of the idempotent uniform-length subsemigroup -/

private noncomputable def lenSet (L : Language Bool) [Fintype L.SyntacticMonoid] (k : ℕ) :
    Finset L.SyntacticMonoid :=
  have := Classical.decPred (fun m : L.SyntacticMonoid =>
    ∃ w : List Bool, w.length = k ∧ L.homSyntacticMonoid (FreeMonoid.ofList w) = m)
  Finset.univ.filter fun m =>
    ∃ w : List Bool, w.length = k ∧ L.homSyntacticMonoid (FreeMonoid.ofList w) = m

private theorem mem_lenSet {L : Language Bool} [Fintype L.SyntacticMonoid] {k : ℕ}
    {m : L.SyntacticMonoid} :
    m ∈ lenSet L k ↔
      ∃ w : List Bool, w.length = k ∧ L.homSyntacticMonoid (FreeMonoid.ofList w) = m := by
  classical
  dsimp only [lenSet]
  rw [Finset.mem_filter]
  simp

private theorem lenSet_add (L : Language Bool) [Fintype L.SyntacticMonoid]
    [DecidableEq L.SyntacticMonoid] (k l : ℕ) :
    lenSet L (k + l) = (lenSet L k ×ˢ lenSet L l).image (fun p => p.1 * p.2) := by
  ext m
  simp only [mem_lenSet, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨w, hlen, rfl⟩
    refine ⟨(L.homSyntacticMonoid (FreeMonoid.ofList (w.take k)),
      L.homSyntacticMonoid (FreeMonoid.ofList (w.drop k))),
      ⟨⟨w.take k, by simp [hlen], rfl⟩, ⟨w.drop k, by simp [hlen], rfl⟩⟩, ?_⟩
    rw [← map_mul]
    have hcat : FreeMonoid.ofList (w.take k) * FreeMonoid.ofList (w.drop k) =
        FreeMonoid.ofList w := by
      rw [← FreeMonoid.ofList_append, List.take_append_drop]
    rw [hcat]
  · rintro ⟨⟨a, b⟩, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, rfl⟩
    refine ⟨u ++ v, by simp [hu, hv], ?_⟩
    rw [FreeMonoid.ofList_append, map_mul]

private theorem exists_idempotent_lenSet (L : Language Bool) [Fintype L.SyntacticMonoid] :
    ∃ d : ℕ, 0 < d ∧ lenSet L (d + d) = lenSet L d := by
  classical
  let f : ℕ → Finset L.SyntacticMonoid := fun k => lenSet L (k + 1)
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let p := j - i
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hshift : ∀ t : ℕ, lenSet L (i + 1 + t + p) = lenSet L (i + 1 + t) := by
    intro t
    induction t with
    | zero =>
      have hj : i + 1 + 0 + p = j + 1 := by omega
      simpa [f, hj] using hEq.symm
    | succ t ih =>
      have h1 : i + 1 + (t + 1) + p = (i + 1 + t + p) + 1 := by omega
      have h2 : i + 1 + (t + 1) = (i + 1 + t) + 1 := by omega
      rw [h1, h2, lenSet_add L (i + 1 + t + p) 1, lenSet_add L (i + 1 + t) 1, ih]
  have hmul : ∀ (a t : ℕ), lenSet L (i + 1 + t + a * p) = lenSet L (i + 1 + t) := by
    intro a
    induction a with
    | zero => intro t; simp
    | succ a ih =>
      intro t
      have h1 : i + 1 + t + (a + 1) * p = i + 1 + (t + a * p) + p := by ring
      rw [h1, hshift, ← add_assoc, ih]
  let d := (i + 1) * p
  have hd : 0 < d := Nat.mul_pos (Nat.succ_pos i) hp
  refine ⟨d, hd, ?_⟩
  have hge : i + 1 ≤ d := Nat.le_mul_of_pos_right _ hp
  have hd_eq : d = i + 1 + (d - (i + 1)) := (Nat.add_sub_cancel' hge).symm
  calc lenSet L (d + d)
      = lenSet L (i + 1 + (d - (i + 1)) + (i + 1) * p) := by congr 1; omega
    _ = lenSet L (i + 1 + (d - (i + 1))) := hmul (i + 1) (d - (i + 1))
    _ = lenSet L d := by rw [← hd_eq]

private theorem lenSet_mul_mem {L : Language Bool} [Fintype L.SyntacticMonoid] {d : ℕ}
    (hidem : lenSet L (d + d) = lenSet L d) {a b : L.SyntacticMonoid}
    (ha : a ∈ lenSet L d) (hb : b ∈ lenSet L d) : a * b ∈ lenSet L d := by
  classical
  rw [← hidem, lenSet_add]
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

private theorem lenSet_pow_mem {L : Language Bool} [Fintype L.SyntacticMonoid] {d : ℕ}
    (hidem : lenSet L (d + d) = lenSet L d) {x : L.SyntacticMonoid} (hx : x ∈ lenSet L d) :
    ∀ k : ℕ, 0 < k → x ^ k ∈ lenSet L d := by
  intro k hk
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k =>
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ]
      exact lenSet_mul_mem hidem (ih (Nat.succ_pos k)) hx

private theorem prod_if_eq_pow {M : Type*} [Monoid M] (x e : M) (he : e * e = e)
    (hcomm : e * x = x * e) {n : ℕ} (v : BitString n) :
    e * (List.ofFn fun i : Fin n => if v i then x else e).prod =
      e * x ^ (Finset.univ.filter fun i : Fin n => v i = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) => v i = true).card =
        (if v 0 then 1 else 0) +
          (Finset.univ.filter fun i : Fin n => v i.succ = true).card := by
      rw [Fin.card_filter_univ_succ]
      cases v 0 <;> simp [add_comm]
    rw [hcard]
    cases hv0 : v 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [he]
      exact ih (fun i => v i.succ)
    | true =>
      simp only [↓reduceIte]
      have h1 : e * x * (List.ofFn fun i : Fin n => if v i.succ then x else e).prod =
          x * (e * (List.ofFn fun i : Fin n => if v i.succ then x else e).prod) := by
        rw [hcomm, mul_assoc]
      rw [h1, ih (fun i => v i.succ), ← mul_assoc, ← hcomm, mul_assoc, ← pow_succ']
      congr 2; omega

private theorem flatten_length_of_uniform {α : Type*} (d : ℕ) (bs : List (List α))
    (hbs : ∀ b ∈ bs, b.length = d) : bs.flatten.length = bs.length * d := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons,
      hbs b (List.mem_cons_self ..), ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))]
    ring

private theorem flatten_getElem_of_uniform {α : Type*} {d : ℕ} (hd : 0 < d) (bs : List (List α))
    (hbs : ∀ b ∈ bs, b.length = d) (m : ℕ) (hm : m < bs.flatten.length) :
    have hk : m / d < bs.length := by
      have hfl := flatten_length_of_uniform d bs hbs
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hfl]; exact hm)
    bs.flatten[m] = bs[m / d][m % d]'(by
      rw [hbs _ (List.getElem_mem hk)]; exact Nat.mod_lt _ hd) := by
  induction bs generalizing m with
  | nil => simp at hm
  | cons b t ih =>
    have hb : b.length = d := hbs b (List.mem_cons_self ..)
    have ht : ∀ b' ∈ t, b'.length = d := fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')
    have hfl_cons : (b :: t).flatten = b ++ t.flatten := List.flatten_cons
    by_cases hmb : m < d
    · have hdiv0 : m / d = 0 := Nat.div_eq_of_lt hmb
      have hmod : m % d = m := Nat.mod_eq_of_lt hmb
      have hget : (b :: t).flatten[m] = b[m]'(by omega) := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_left (by omega)]
      rw [hget]
      simp [hdiv0, hmod]
    · have hdiv_s : m / d = (m - d) / d + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel (show d ≤ m by omega)]
        rw [Nat.add_div_right _ hd]
      have hmod_s : m % d = (m - d) % d := by
        conv_lhs => rw [← Nat.sub_add_cancel (show d ≤ m by omega)]
        rw [Nat.add_mod_right]
      have hm' : m - d < t.flatten.length := by
        rw [hfl_cons, List.length_append, hb] at hm; omega
      have hget : (b :: t).flatten[m] = t.flatten[m - d]'hm' := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_right (by omega)]
        congr 1; rw [hb]
      rw [hget, ih ht (m - d) hm']
      simp [hdiv_s, hmod_s]

/-- Core Straubing lemma: for a regular language `L ∈ AC⁰`, the idempotent uniform-length
subsemigroup `lenSet L d` of `L.SyntacticMonoid` is aperiodic. -/
private theorem lenSet_aperiodic_of_mem_AC0 {L : Language Bool} [Fintype L.SyntacticMonoid]
    (hac0 : L ∈ AC0) {d : ℕ} (hd : 0 < d) (hidem : lenSet L (d + d) = lenSet L d)
    {x : L.SyntacticMonoid} (hx : x ∈ lenSet L d) :
    ∃ n : ℕ, x ^ (n + 1) = x ^ (n + 2) := by
  classical
  by_contra hnot
  push Not at hnot
  have hex_per : ∃ q : ℕ, 0 < q ∧ ∃ m : ℕ, 0 < m ∧ x ^ (m + q) = x ^ m := by
    obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => x ^ (k + 1))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine ⟨j - i, Nat.sub_pos_of_lt hlt, i + 1, Nat.succ_pos i, ?_⟩
    have : i + 1 + (j - i) = j + 1 := by omega
    rw [this]; exact hEq.symm
  set q := Nat.find hex_per with hq_def
  have hq_spec := Nat.find_spec hex_per
  have hq_pos : 0 < q := hq_spec.1
  obtain ⟨m, hm_pos, hmx⟩ := hq_spec.2
  have hmx' : x ^ (m + q) = x ^ m := hmx
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt2
    have hq1 : q = 1 := by omega
    rw [hq1] at hmx'
    exact hnot (m - 1) (by
      have hm1 : m - 1 + 1 = m := by omega
      have hm2 : m - 1 + 2 = m + 1 := by omega
      rw [hm1, hm2]; exact hmx'.symm)
  have hper_ge : ∀ k : ℕ, m ≤ k → x ^ (k + q) = x ^ k := by
    intro k hk
    have hk' : k = m + (k - m) := (Nat.add_sub_cancel' hk).symm
    rw [hk', add_right_comm, pow_add, hmx', ← pow_add]
  have hper_mul : ∀ (k t : ℕ), m ≤ k → x ^ (k + t * q) = x ^ k := by
    intro k t hk
    induction t with
    | zero => simp
    | succ t ih =>
      have : k + (t + 1) * q = (k + t * q) + q := by ring
      rw [this, hper_ge (k + t * q) (by omega), ih]
  let m' := m * q
  have hm'_ge : m ≤ m' := Nat.le_mul_of_pos_right m hq_pos
  have hm'_pos : 0 < m' := Nat.mul_pos hm_pos hq_pos
  let e : L.SyntacticMonoid := x ^ m'
  have he_idem : e * e = e := by
    dsimp only [e]
    rw [← pow_add]
    exact hper_mul m' m hm'_ge
  have he_comm : e * x = x * e := by
    dsimp only [e]; rw [← pow_succ, ← pow_succ']
  have he_mod : ∀ k : ℕ, e * x ^ k = e * x ^ (k % q) := by
    intro k
    dsimp only [e]
    rw [← pow_add, ← pow_add]
    have hdiv := Nat.div_add_mod k q
    calc x ^ (m' + k)
        = x ^ (m' + (k % q) + (k / q) * q) := by congr 1; linarith
      _ = x ^ (m' + k % q) := hper_mul (m' + k % q) (k / q) (by omega)
  have hex_ne : e * x ≠ e := by
    intro heq
    have h1 : x ^ (m' + 1) = x ^ m' := by simpa [e, pow_succ] using heq
    have hq_le1 : q ≤ 1 := Nat.find_min' hex_per ⟨Nat.zero_lt_one, m', hm'_pos, h1⟩
    omega
  have he_mem : e ∈ lenSet L d := lenSet_pow_mem hidem hx m' hm'_pos
  obtain ⟨u_x, hux_len, hux_hom⟩ := mem_lenSet.mp hx
  obtain ⟨u_e, hue_len, hue_hom⟩ := mem_lenSet.mp he_mem
  have hnot_eq : ¬ L.MyhillCongruence.eq (u_e ++ u_x) u_e := by
    intro hmc
    have hhom := Language.homSyntacticMonoid_iff_myhillCongruence.mpr hmc
    rw [FreeMonoid.ofList_append, map_mul, hue_hom, hux_hom] at hhom
    exact hex_ne hhom
  change ¬ ∀ p s : List Bool, p ++ (u_e ++ u_x) ++ s ∈ L ↔ p ++ u_e ++ s ∈ L at hnot_eq
  push Not at hnot_eq
  obtain ⟨p, s, hdiff⟩ := hnot_eq
  let S : Set ℕ := { r : ℕ | p ++ u_e ++ (List.replicate r u_x).flatten ++ s ∈ L }
  have h0_mem : 0 ∈ S ↔ p ++ u_e ++ s ∈ L := by simp [S]
  have h1_mem : 1 ∈ S ↔ p ++ (u_e ++ u_x) ++ s ∈ L := by
    simp [S, List.append_assoc]
  have hflip : (0 ∈ S) ↔ ((0 + 1) % q ∉ S) := by
    rw [zero_add, Nat.mod_eq_of_lt (show 1 < q by omega), h0_mem, h1_mem]
    tauto
  let lenFn : ℕ → ℕ := fun n => p.length + d + n * d + s.length
  let litOf (n : ℕ) (j : Fin (lenFn n)) : ProjLit n :=
    if h1 : j.val < p.length then
      .const (p[j.val]'h1)
    else if h2 : j.val < p.length + d then
      .const (u_e[j.val - p.length]'(by omega))
    else if h3 : j.val < p.length + d + n * d then
      let off := j.val - (p.length + d)
      let i : Fin n := ⟨off / d, Nat.div_lt_of_lt_mul (by
        have : off < n * d := by omega
        linarith)⟩
      let t := off % d
      let bx := u_x[t]'(by rw [hux_len]; exact Nat.mod_lt _ hd)
      let be := u_e[t]'(by rw [hue_len]; exact Nat.mod_lt _ hd)
      if bx = be then .const bx else if bx then .pos i else .neg i
    else
      .const (s[j.val - (p.length + d + n * d)]'(by
        have := j.isLt; dsimp only [lenFn] at this; omega))
  have hword_eq : ∀ (n : ℕ) (v : BitString n),
      List.ofFn (fun j : Fin (lenFn n) => (litOf n j).eval v) =
        p ++ u_e ++ (List.ofFn fun i : Fin n => if v i then u_x else u_e).flatten ++ s := by
    intro n v
    let blocks : List (List Bool) := List.ofFn fun i : Fin n => if v i then u_x else u_e
    change _ = p ++ u_e ++ blocks.flatten ++ s
    have hbs : ∀ b ∈ blocks, b.length = d := by
      intro b hb
      rw [List.mem_ofFn] at hb
      obtain ⟨i, rfl⟩ := hb
      split_ifs <;> assumption
    have hbl_len : blocks.flatten.length = n * d := by
      rw [flatten_length_of_uniform d blocks hbs]; simp [blocks]
    have hpu_len : (p ++ u_e).length = p.length + d := by rw [List.length_append, hue_len]
    have hpre_len : (p ++ u_e ++ blocks.flatten).length = p.length + d + n * d := by
      rw [List.length_append, hpu_len, hbl_len]
    have hlen_rhs : (p ++ u_e ++ blocks.flatten ++ s).length = lenFn n := by
      rw [List.length_append, hpre_len]
    refine List.ext_getElem (by rw [List.length_ofFn, hlen_rhs]) fun j hj1 hj2 => ?_
    rw [List.getElem_ofFn]
    have hj : j < lenFn n := by simpa using hj1
    by_cases h1 : j < p.length
    · simp only [litOf, h1, ↓reduceDIte, ProjLit.eval_const]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left h1]
    · by_cases h2 : j < p.length + d
      · simp only [litOf, h1, h2, ↓reduceDIte, ProjLit.eval_const]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
      · by_cases h3 : j < p.length + d + n * d
        · simp only [litOf, h1, h2, h3, ↓reduceDIte]
          let off := j - (p.length + d)
          have hoff_lt : off < n * d := by omega
          have hidx_i : off / d < n := Nat.div_lt_of_lt_mul (by linarith)
          have hidx_t : off % d < d := Nat.mod_lt _ hd
          have hrhs : (p ++ u_e ++ blocks.flatten ++ s)[j] =
              (if v ⟨off / d, hidx_i⟩ then u_x else u_e)[off % d]'(by split_ifs <;> omega) := by
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hfl_get :=
              flatten_getElem_of_uniform hd blocks hbs off (by rw [hbl_len]; exact hoff_lt)
            have hblocks_eq : blocks.flatten[j - (p ++ u_e).length]'(by omega) =
                blocks.flatten[off]'(by rw [hbl_len]; exact hoff_lt) := by
              congr 1; dsimp only [off]; rw [hpu_len]
            rw [hblocks_eq, hfl_get]
            simp [blocks]
          rw [hrhs]
          have hv_def : v ⟨off / d, hidx_i⟩ =
              v ⟨(j - (p.length + d)) / d, Nat.div_lt_of_lt_mul (by
                have : j - (p.length + d) < n * d := by omega
                linarith)⟩ := rfl
          cases hbx : u_x[off % d]'(by rw [hux_len]; exact hidx_t) <;>
            cases hbe : u_e[off % d]'(by rw [hue_len]; exact hidx_t) <;>
            cases hv : v ⟨off / d, hidx_i⟩ <;>
            simp [ProjLit.eval_const, ProjLit.eval_pos, ProjLit.eval_neg,
              ← hv_def, hbx, hbe, hv]
        · simp only [litOf, h1, h2, h3, ↓reduceDIte, ProjLit.eval_const]
          rw [List.getElem_append_right (by omega)]
          congr 1; rw [hpre_len]
  have hmem_in_AC0 : Language.ofSlices (modPredSlice q S) ∈ AC0 := by
    refine constDepth_of_projection (Signature.Hom.id Unbounded.signature) hac0 (by fun_prop)
      litOf ?_
    intro n v
    rw [Language.slice_ofSlices]
    apply Bool.eq_iff_iff.mpr
    rw [Language.slice_eq_true_iff, hword_eq n v]
    have hhom_eq : L.homSyntacticMonoid (FreeMonoid.ofList
        (p ++ u_e ++ (List.ofFn fun i : Fin n => if v i then u_x else u_e).flatten ++ s)) =
        L.homSyntacticMonoid (FreeMonoid.ofList
          (p ++ u_e ++ (List.replicate
            ((Finset.univ.filter fun i : Fin n => v i = true).card % q) u_x).flatten ++ s)) := by
      have hflat_hom : ∀ (bs : List (List Bool)),
          L.homSyntacticMonoid (FreeMonoid.ofList bs.flatten) =
            (bs.map fun b => L.homSyntacticMonoid (FreeMonoid.ofList b)).prod := by
        intro bs
        induction bs with
        | nil => simp
        | cons b t ih =>
          rw [List.flatten_cons, FreeMonoid.ofList_append, map_mul, ih, List.map_cons,
            List.prod_cons]
      have hrep_hom : ∀ r : ℕ,
          L.homSyntacticMonoid (FreeMonoid.ofList (List.replicate r u_x).flatten) = x ^ r := by
        intro r
        rw [hflat_hom, List.map_replicate, List.prod_replicate, hux_hom]
      have hofFn_hom :
          L.homSyntacticMonoid (FreeMonoid.ofList
            (List.ofFn fun i : Fin n => if v i then u_x else u_e).flatten) =
          (List.ofFn fun i : Fin n => if v i then x else e).prod := by
        rw [hflat_hom]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_ofFn]
        split_ifs <;> assumption
      simp only [FreeMonoid.ofList_append, map_mul, hue_hom, hofFn_hom, hrep_hom]
      rw [mul_assoc (L.homSyntacticMonoid (FreeMonoid.ofList p)) e,
        prod_if_eq_pow x e he_idem he_comm v, he_mod, ← mul_assoc]
    have hmc := Language.homSyntacticMonoid_iff_myhillCongruence.mp hhom_eq
    have hiff := hmc [] []
    simp only [List.nil_append, List.append_nil] at hiff
    rw [hiff]
    simp [modPredSlice_eq_decide, S]
  exact modPredSlice_notMem_AC0 hq_ge2 (r := 0) (by omega) hflip hmem_in_AC0

/-! ### Part 2: Direct `PastLTLMod (Fin d → Bool)` → `FO[Mod]` block translation -/

/-- Aperiodic monoid wrapper `Option { x : M // x ∈ lenSet L d }` for `d`-block products. -/
private structure BlockMon (L : Language Bool) [Fintype L.SyntacticMonoid] (d : ℕ)
    (hidem : lenSet L (d + d) = lenSet L d) where
  val : Option { x : L.SyntacticMonoid // x ∈ lenSet L d }

private theorem BlockMon.ext {L : Language Bool} [Fintype L.SyntacticMonoid] {d : ℕ}
    {hidem : lenSet L (d + d) = lenSet L d} {a b : BlockMon L d hidem} (h : a.val = b.val) :
    a = b := by cases a; cases b; congr

private instance {L : Language Bool} [Fintype L.SyntacticMonoid] {d : ℕ}
    {hidem : lenSet L (d + d) = lenSet L d} : Finite (BlockMon L d hidem) :=
  Finite.of_injective BlockMon.val fun _ _ h => BlockMon.ext h

private instance {L : Language Bool} [Fintype L.SyntacticMonoid] {d : ℕ}
    {hidem : lenSet L (d + d) = lenSet L d} : Monoid (BlockMon L d hidem) where
  one := ⟨none⟩
  mul a b := ⟨match a.val, b.val with
    | none, y => y
    | x, none => x
    | some x, some y => some ⟨x.1 * y.1, lenSet_mul_mem hidem x.2 y.2⟩⟩
  one_mul a := BlockMon.ext (by rcases a with ⟨_ | x⟩ <;> rfl)
  mul_one a := BlockMon.ext (by rcases a with ⟨_ | x⟩ <;> rfl)
  mul_assoc a b c := BlockMon.ext (by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;> rcases c with ⟨_ | z⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact congrArg some (Subtype.ext (mul_assoc x.1 y.1 z.1)))

private theorem blockMon_pow_some {L : Language Bool} [Fintype L.SyntacticMonoid] {d : ℕ}
    {hidem : lenSet L (d + d) = lenSet L d} (a : { x : L.SyntacticMonoid // x ∈ lenSet L d }) :
    ∀ k : ℕ, (⟨some a⟩ : BlockMon L d hidem) ^ (k + 1) =
      ⟨some ⟨a.1 ^ (k + 1), lenSet_pow_mem hidem a.2 (k + 1) (Nat.succ_pos k)⟩⟩ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply BlockMon.ext
    exact congrArg some (Subtype.ext (by simp [pow_succ]))

private theorem isAperiodicMonoid_blockMon {L : Language Bool} [Fintype L.SyntacticMonoid]
    (hac0 : L ∈ AC0) {d : ℕ} (hd : 0 < d) (hidem : lenSet L (d + d) = lenSet L d) :
    IsAperiodicMonoid (BlockMon L d hidem) := by
  intro x
  rcases x with ⟨_ | a⟩
  · refine ⟨0, ?_⟩
    change (1 : BlockMon L d hidem) ^ 1 = (1 : BlockMon L d hidem) ^ 2
    simp
  · obtain ⟨n, hn⟩ := lenSet_aperiodic_of_mem_AC0 hac0 hd hidem a.2
    refine ⟨n + 1, ?_⟩
    rw [blockMon_pow_some a (n + 1), blockMon_pow_some a n]
    exact BlockMon.ext (congrArg some (Subtype.ext hn.symm))

/-- Helper formulas in `wordMonLanguage Bool`. -/
private abbrev WBF (k : ℕ) := (wordMonLanguage Bool).BoundedFormula Empty k

private def wVar {k : ℕ} (i : Fin k) : (wordMonLanguage Bool).Term (Empty ⊕ Fin k) :=
  FirstOrder.Language.Term.var (.inr i)

private def wLt {k : ℕ} (i j : Fin k) : WBF k :=
  FirstOrder.Language.BoundedFormula.rel WordMonRel.lt ![wVar i, wVar j]

private def wEq {k : ℕ} (i j : Fin k) : WBF k :=
  FirstOrder.Language.BoundedFormula.equal (wVar i) (wVar j)

private def wLet {k : ℕ} (a : Bool) (i : Fin k) : WBF k :=
  FirstOrder.Language.BoundedFormula.rel (WordMonRel.letter a) ![wVar i]

private def wMod {k : ℕ} (d r : ℕ) (i : Fin k) : WBF k :=
  FirstOrder.Language.BoundedFormula.rel (WordMonRel.mon (modPred d r)) ![wVar i]

private def wNot {k : ℕ} (φ : WBF k) : WBF k := φ.imp .falsum
private def wAnd {k : ℕ} (φ ψ : WBF k) : WBF k := wNot (φ.imp (wNot ψ))
private def wOr {k : ℕ} (φ ψ : WBF k) : WBF k := (wNot φ).imp ψ
private def wEx {k : ℕ} (φ : WBF (k + 1)) : WBF k := wNot (wNot φ).all

private def wAllList {k : ℕ} : List (WBF k) → WBF k
  | [] => wNot .falsum
  | φ :: l => wAnd φ (wAllList l)

private def wAnyList {k : ℕ} : List (WBF k) → WBF k
  | [] => .falsum
  | φ :: l => wOr φ (wAnyList l)

private theorem isMod_wLt {k : ℕ} (i j : Fin k) : WordMonFormula.IsMod (wLt i j) := trivial
private theorem isMod_wEq {k : ℕ} (i j : Fin k) : WordMonFormula.IsMod (wEq i j) := trivial
private theorem isMod_wLet {k : ℕ} (a : Bool) (i : Fin k) :
    WordMonFormula.IsMod (wLet a i) := trivial
private theorem isMod_wNot {k : ℕ} {φ : WBF k} (h : WordMonFormula.IsMod φ) :
    WordMonFormula.IsMod (wNot φ) := ⟨h, trivial⟩

private theorem isMod_wAnd {k : ℕ} {φ ψ : WBF k} (h1 : WordMonFormula.IsMod φ)
    (h2 : WordMonFormula.IsMod ψ) : WordMonFormula.IsMod (wAnd φ ψ) :=
  isMod_wNot ⟨h1, isMod_wNot h2⟩

private theorem isMod_wOr {k : ℕ} {φ ψ : WBF k} (h1 : WordMonFormula.IsMod φ)
    (h2 : WordMonFormula.IsMod ψ) : WordMonFormula.IsMod (wOr φ ψ) :=
  ⟨isMod_wNot h1, h2⟩

private theorem isMod_wEx {k : ℕ} {φ : WBF (k + 1)} (h : WordMonFormula.IsMod φ) :
    WordMonFormula.IsMod (wEx φ) :=
  isMod_wNot (isMod_wNot h)

private theorem isMod_wAllList {k : ℕ} {l : List (WBF k)}
    (hl : ∀ φ ∈ l, WordMonFormula.IsMod φ) : WordMonFormula.IsMod (wAllList l) := by
  induction l with
  | nil => exact isMod_wNot trivial
  | cons φ t ih =>
    exact isMod_wAnd (hl φ (List.mem_cons_self ..))
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

private theorem isMod_wAnyList {k : ℕ} {l : List (WBF k)}
    (hl : ∀ φ ∈ l, WordMonFormula.IsMod φ) : WordMonFormula.IsMod (wAnyList l) := by
  induction l with
  | nil => trivial
  | cons φ t ih =>
    exact isMod_wOr (hl φ (List.mem_cons_self ..))
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

private theorem realize_wLt (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (i j : Fin k)
    (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wLt i j).Realize v xs) ↔ xs i < xs j := Iff.rfl

private theorem realize_wEq (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (i j : Fin k)
    (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wEq i j).Realize v xs) ↔ xs i = xs j := Iff.rfl

private theorem realize_wLet (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (a : Bool)
    (i : Fin k) (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wLet a i).Realize v xs) ↔ w[xs i] = a := Iff.rfl

private theorem realize_wMod (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (d r : ℕ)
    (i : Fin k) (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wMod d r i).Realize v xs) ↔
      (xs i).val % d = r % d := Iff.rfl

private theorem realize_wNot (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (φ : WBF k)
    (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wNot φ).Realize v xs) ↔
      ¬ (let _ := wordMonStructure w; φ.Realize v xs) := by
  simp [wNot, FirstOrder.Language.BoundedFormula.Realize]

private theorem realize_wAnd (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (φ ψ : WBF k)
    (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wAnd φ ψ).Realize v xs) ↔
      (let _ := wordMonStructure w; φ.Realize v xs) ∧
        (let _ := wordMonStructure w; ψ.Realize v xs) := by
  simp [wAnd, wNot, FirstOrder.Language.BoundedFormula.Realize]

private theorem realize_wOr (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (φ ψ : WBF k)
    (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wOr φ ψ).Realize v xs) ↔
      (let _ := wordMonStructure w; φ.Realize v xs) ∨
        (let _ := wordMonStructure w; ψ.Realize v xs) := by
  simp [wOr, wNot, FirstOrder.Language.BoundedFormula.Realize]; tauto

private theorem realize_wEx (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (φ : WBF (k + 1))
    (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wEx φ).Realize v xs) ↔
      ∃ a : Fin w.length, (let _ := wordMonStructure w; φ.Realize v (Fin.snoc xs a)) := by
  simp [wEx, wNot, FirstOrder.Language.BoundedFormula.Realize]

private theorem realize_wAllList (w : List Bool) {k : ℕ} (v : Empty → Fin w.length)
    (l : List (WBF k)) (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wAllList l).Realize v xs) ↔
      ∀ φ ∈ l, (let _ := wordMonStructure w; φ.Realize v xs) := by
  induction l with
  | nil => simp [wAllList, wNot, FirstOrder.Language.BoundedFormula.Realize]
  | cons φ t ih => simp [wAllList, realize_wAnd, ih]

private theorem realize_wAnyList (w : List Bool) {k : ℕ} (v : Empty → Fin w.length)
    (l : List (WBF k)) (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wAnyList l).Realize v xs) ↔
      ∃ φ ∈ l, (let _ := wordMonStructure w; φ.Realize v xs) := by
  induction l with
  | nil => simp [wAnyList, FirstOrder.Language.BoundedFormula.Realize]
  | cons φ t ih => simp [wAnyList, realize_wOr, ih]

/-- Immediate successor relation `y = x + 1` in `wordMonLanguage Bool`. -/
private def wSucc {k : ℕ} (x y : Fin k) : WBF k :=
  wAnd (wLt x y)
    ((wNot (wAnd (wLt x.castSucc (Fin.last k)) (wLt (Fin.last k) y.castSucc))).all)

private theorem isMod_wSucc {k : ℕ} (x y : Fin k) : WordMonFormula.IsMod (wSucc x y) :=
  isMod_wAnd (isMod_wLt _ _) (isMod_wNot (isMod_wAnd (isMod_wLt _ _) (isMod_wLt _ _)))

private theorem realize_wSucc (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (x y : Fin k)
    (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wSucc x y).Realize v xs) ↔
      (xs y).val = (xs x).val + 1 := by
  simp only [wSucc, realize_wAnd, realize_wLt, FirstOrder.Language.BoundedFormula.realize_all,
    realize_wNot, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hgt : (xs x).val + 1 < (xs y).val := by
      have := Fin.lt_def.mp hlt; omega
    exact hno ⟨(xs x).val + 1, lt_trans hgt (xs y).isLt⟩
      ⟨Fin.lt_def.mpr (Nat.lt_succ_self _), Fin.lt_def.mpr hgt⟩
  · intro heq
    refine ⟨Fin.lt_def.mpr (by omega), fun z ⟨h1, h2⟩ => ?_⟩
    have := Fin.lt_def.mp h1; have := Fin.lt_def.mp h2; omega

/-- Distance relation `y = x + t` in `wordMonLanguage Bool`. -/
private def wDist : (t : ℕ) → {k : ℕ} → Fin k → Fin k → WBF k
  | 0, _, x, y => wEq x y
  | t + 1, k, x, y => wEx (wAnd (wSucc x.castSucc (Fin.last k)) (wDist t (Fin.last k) y.castSucc))

private theorem isMod_wDist (t : ℕ) :
    ∀ {k : ℕ} (x y : Fin k), WordMonFormula.IsMod (wDist t x y) := by
  induction t with
  | zero => intro _ _ _; exact isMod_wEq _ _
  | succ t ih => intro k x y; exact isMod_wEx (isMod_wAnd (isMod_wSucc _ _) (ih _ _))

private theorem realize_wDist (w : List Bool) (t : ℕ) :
    ∀ {k : ℕ} (v : Empty → Fin w.length) (x y : Fin k) (xs : Fin k → Fin w.length),
      (let _ := wordMonStructure w; (wDist t x y).Realize v xs) ↔
        (xs y).val = (xs x).val + t := by
  induction t with
  | zero =>
    intro k v x y xs
    simp [wDist, realize_wEq, Fin.ext_iff, eq_comm]
  | succ t ih =>
    intro k v x y xs
    simp only [wDist, realize_wEx, realize_wAnd, realize_wSucc, ih, Fin.snoc_castSucc,
      Fin.snoc_last]
    constructor
    · rintro ⟨z, hz1, hz2⟩; omega
    · intro heq
      refine ⟨⟨(xs x).val + 1, by omega⟩, rfl, by dsimp only; omega⟩

/-- Position `x + t` exists and carries letter `a`. -/
private def wAtOffset {k : ℕ} (t : ℕ) (a : Bool) (x : Fin k) : WBF k :=
  wEx (wAnd (wDist t x.castSucc (Fin.last k)) (wLet a (Fin.last k)))

private theorem isMod_wAtOffset {k : ℕ} (t : ℕ) (a : Bool) (x : Fin k) :
    WordMonFormula.IsMod (wAtOffset t a x) :=
  isMod_wEx (isMod_wAnd (isMod_wDist t _ _) (isMod_wLet _ _))

private theorem realize_wAtOffset (w : List Bool) {k : ℕ} (v : Empty → Fin w.length) (t : ℕ)
    (a : Bool) (x : Fin k) (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wAtOffset t a x).Realize v xs) ↔
      ∃ h : (xs x).val + t < w.length, w[(xs x).val + t]'h = a := by
  simp only [wAtOffset, realize_wEx, realize_wAnd, realize_wDist, realize_wLet,
    Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨z, hz, hlet⟩
    refine ⟨by omega, ?_⟩
    have hzeq : z = ⟨(xs x).val + t, by omega⟩ := Fin.ext hz
    simpa [hzeq] using hlet
  · rintro ⟨h, hlet⟩
    exact ⟨⟨(xs x).val + t, h⟩, rfl, hlet⟩

/-- Position `x` is the start of a full `d`-block (`x % d = 0` and `x + d - 1 < |w|`). -/
private def wBlockStart (d : ℕ) {k : ℕ} (x : Fin k) : WBF k :=
  wAnd (wMod d 0 x) (wEx (wDist (d - 1) x.castSucc (Fin.last k)))

private theorem isMod_wBlockStart {d : ℕ} (hd : 0 < d) {k : ℕ} (x : Fin k) :
    WordMonFormula.IsMod (wBlockStart d x) :=
  isMod_wAnd ⟨d, 0, hd, rfl⟩ (isMod_wEx (isMod_wDist (d - 1) _ _))

private theorem realize_wBlockStart (w : List Bool) {d : ℕ} (hd : 0 < d) {k : ℕ}
    (v : Empty → Fin w.length) (x : Fin k) (xs : Fin k → Fin w.length) :
    (let _ := wordMonStructure w; (wBlockStart d x).Realize v xs) ↔
      (xs x).val % d = 0 ∧ (xs x).val + d ≤ w.length := by
  simp only [wBlockStart, realize_wAnd, realize_wMod, realize_wEx, realize_wDist,
    Fin.snoc_castSucc, Fin.snoc_last, Nat.zero_mod]
  constructor
  · rintro ⟨hmod, z, hz⟩
    exact ⟨hmod, by omega⟩
  · rintro ⟨hmod, hle⟩
    exact ⟨hmod, ⟨(xs x).val + (d - 1), by omega⟩, rfl⟩

/-- The sequence of `w.length / d` full `d`-blocks of a Boolean word `w`. -/
private def toBlocks (d : ℕ) (w : List Bool) : List (Fin d → Bool) :=
  List.ofFn fun b : Fin (w.length / d) => fun t : Fin d =>
    w[b.val * d + t.val]'(by
      have h1 : (b.val + 1) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d b.isLt
      have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self w.length d
      linarith [t.isLt])

private theorem toBlocks_length (d : ℕ) (w : List Bool) :
    (toBlocks d w).length = w.length / d := by
  simp [toBlocks]

private theorem flatten_toBlocks_eq_take (d : ℕ) (w : List Bool) :
    ((toBlocks d w).map List.ofFn).flatten = w.take ((w.length / d) * d) := by
  let q := w.length / d
  have hqd_le : q * d ≤ w.length := Nat.div_mul_le_self w.length d
  have hpref : ∀ (m : ℕ) (hmq : m ≤ q),
      (List.ofFn fun b : Fin m =>
        List.ofFn fun t : Fin d =>
          w[b.val * d + t.val]'(by
            have h1 : (b.val + 1) * d ≤ m * d := Nat.mul_le_mul_right d b.isLt
            have h2 : m * d ≤ q * d := Nat.mul_le_mul_right d hmq
            linarith [t.isLt])).flatten = w.take (m * d) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmq
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hlt_take : (w.take (m * d)).length = m * d :=
        List.length_take_of_le (le_trans (Nat.mul_le_mul_right d (by omega)) hqd_le)
      refine List.ext_getElem (by
          rw [List.length_append, hlt_take, List.length_ofFn,
            List.length_take_of_le (le_trans (Nat.mul_le_mul_right d hmq) hqd_le)]
          ring) fun i hi1 hi2 => ?_
      by_cases him : i < m * d
      · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by omega), List.getElem_ofFn, List.getElem_take]
        congr 1; dsimp only; rw [hlt_take]; omega
  have hmap_eq : (toBlocks d w).map List.ofFn =
      List.ofFn fun b : Fin q =>
        List.ofFn fun t : Fin d =>
          w[b.val * d + t.val]'(by
            have h1 : (b.val + 1) * d ≤ q * d := Nat.mul_le_mul_right d b.isLt
            linarith [t.isLt]) := by
    refine List.ext_getElem (by simp [toBlocks, q]) fun i hi1 hi2 => ?_
    simp [toBlocks]
  rw [hmap_eq]
  exact hpref q le_rfl

private theorem flatten_toBlocks_append_tail (d : ℕ) (w : List Bool) :
    ((toBlocks d w).map List.ofFn).flatten ++ w.drop ((w.length / d) * d) = w := by
  rw [flatten_toBlocks_eq_take d w, List.take_append_drop]

/-- Translate a pure `PastLTLMod (Fin d → Bool)` formula on `d`-blocks directly into a
`wordMonLanguage Bool` formula using only `modPred d 0`. -/
private def trBlock {d : ℕ} : PastLTLMod (Fin d → Bool) → {k : ℕ} → Fin k → WBF k
  | .letter blk, _, x =>
    wAllList ((List.finRange d).map fun t : Fin d => wAtOffset t.val (blk t) x)
  | .falsum, _, _ => .falsum
  | .imp φ ψ, _, x => (trBlock φ x).imp (trBlock ψ x)
  | .mon _, _, _ => .falsum
  | .modCount _ _ _, _, _ => .falsum
  | .prev φ, k, x =>
    wEx (wAnd (wDist d (Fin.last k) x.castSucc) (trBlock φ (Fin.last k)))
  | .since φ ψ, k, x =>
    wEx (wAnd (wAnd (wBlockStart d (Fin.last k)) (wLt (Fin.last k) x.castSucc))
      (wAnd (trBlock ψ (Fin.last k))
        (((wAnd (wBlockStart d (Fin.last (k + 1)))
          (wAnd (wLt (Fin.last k).castSucc (Fin.last (k + 1)))
            (wLt (Fin.last (k + 1)) x.castSucc.castSucc))).imp
          (trBlock φ (Fin.last (k + 1)))).all)))

private theorem isMod_trBlock {d : ℕ} (hd : 0 < d) (φ : PastLTLMod (Fin d → Bool)) :
    ∀ {k : ℕ} (x : Fin k), WordMonFormula.IsMod (trBlock φ x) := by
  induction φ with
  | letter blk =>
    intro k x
    refine isMod_wAllList fun χ hχ => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hχ
    exact isMod_wAtOffset t.val (blk t) x
  | falsum | mon _ | modCount _ _ _ => intro _ _; trivial
  | imp _ _ ih1 ih2 => intro k x; exact ⟨ih1 x, ih2 x⟩
  | prev _ ih => intro k x; exact isMod_wEx (isMod_wAnd (isMod_wDist d _ _) (ih _))
  | since _ _ ih1 ih2 =>
    intro k x
    exact isMod_wEx (isMod_wAnd (isMod_wAnd (isMod_wBlockStart hd _) (isMod_wLt _ _))
      (isMod_wAnd (ih2 _) ⟨isMod_wAnd (isMod_wBlockStart hd _)
        (isMod_wAnd (isMod_wLt _ _) (isMod_wLt _ _)), ih1 _⟩))

private theorem realize_trBlock {d : ℕ} (hd : 0 < d) (w : List Bool)
    (φ : PastLTLMod (Fin d → Bool)) (hpure : φ.IsPurePast) :
    ∀ {k : ℕ} (v : Empty → Fin w.length) (x : Fin k) (xs : Fin k → Fin w.length)
      (b : Fin (toBlocks d w).length),
      (xs x).val = b.val * d →
      ((let _ := wordMonStructure w; (trBlock φ x).Realize v xs) ↔
        φ.eval (toBlocks d w) b) := by
  induction φ with
  | letter blk =>
    intro k v x xs b hxb
    simp only [trBlock, realize_wAllList, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, realize_wAtOffset, PastLTLMod.eval_letter]
    have hbq : b.val < w.length / d := by simpa [toBlocks_length] using b.isLt
    have hget : ∀ t : Fin d, (toBlocks d w)[b] t = w[b.val * d + t.val]'(by
        have h1 : (b.val + 1) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d hbq
        have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self w.length d
        linarith [t.isLt]) := by
      intro t
      have h1 : (toBlocks d w)[b] = (toBlocks d w)[b.val]'b.isLt := rfl
      rw [h1]
      exact congrFun (List.getElem_ofFn (i := b.val) (h := by simpa [toBlocks] using b.isLt)) t
    constructor
    · intro h
      funext t
      obtain ⟨hbound, hlet⟩ := h t
      rw [hget t]
      simpa [hxb] using hlet
    · intro heq t
      have hlt : b.val * d + t.val < w.length := by
        have h1 : (b.val + 1) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d hbq
        have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self w.length d
        linarith [t.isLt]
      refine ⟨by omega, ?_⟩
      have hbt := congrFun heq t
      rw [hget t] at hbt
      simpa [hxb] using hbt
  | falsum => intro _ _ _ _ _ _; exact Iff.rfl
  | mon _ | modCount _ _ _ => exact hpure.elim
  | imp φ₁ φ₂ ih1 ih2 =>
    intro k v x xs b hxb
    change ((let _ := wordMonStructure w; (trBlock φ₁ x).Realize v xs) →
        (let _ := wordMonStructure w; (trBlock φ₂ x).Realize v xs)) ↔
      (φ₁.eval (toBlocks d w) b → φ₂.eval (toBlocks d w) b)
    rw [ih1 hpure.1 v x xs b hxb, ih2 hpure.2 v x xs b hxb]
  | prev φ ih =>
    intro k v x xs b hxb
    simp only [trBlock, realize_wEx, realize_wAnd, realize_wDist, Fin.snoc_castSucc, Fin.snoc_last,
      PastLTLMod.eval_prev]
    have hbq : b.val < w.length / d := by simpa [toBlocks_length] using b.isLt
    constructor
    · rintro ⟨z, hz, hφ⟩
      have hbpos : 0 < b.val := by
        by_contra hb0
        have : b.val = 0 := by omega
        rw [this, zero_mul] at hxb
        omega
      let b' : Fin (toBlocks d w).length := ⟨b.val - 1, by omega⟩
      have hz_eq : z.val = b'.val * d := by
        dsimp only [b']; rw [Nat.sub_mul, one_mul]; omega
      refine ⟨hbpos, ?_⟩
      exact (ih hpure v (Fin.last k) (Fin.snoc xs z) b' (by simpa using hz_eq)).mp hφ
    · rintro ⟨hbpos, hφ⟩
      let b' : Fin (toBlocks d w).length := ⟨b.val - 1, by omega⟩
      have hlt : b'.val * d < w.length := by
        have h1 : b'.val * d < b.val * d := Nat.mul_lt_mul_of_pos_right (by dsimp [b']; omega) hd
        omega
      let z : Fin w.length := ⟨b'.val * d, hlt⟩
      refine ⟨z, ?_, (ih hpure v (Fin.last k) (Fin.snoc xs z) b' (by simp [z])).mpr hφ⟩
      dsimp only [z, b']
      rw [hxb, Nat.sub_mul, one_mul]
      have : d ≤ b.val * d := Nat.le_mul_of_pos_left d hbpos
      omega
  | since φ₁ φ₂ ih1 ih2 =>
    intro k v x xs b hxb
    simp only [trBlock, realize_wEx, realize_wAnd, realize_wBlockStart w hd, realize_wLt,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp, Fin.snoc_castSucc, Fin.snoc_last,
      PastLTLMod.eval_since]
    have hlen : (toBlocks d w).length = w.length / d := toBlocks_length d w
    constructor
    · rintro ⟨y, ⟨⟨hymod, hyle⟩, hyx⟩, hφ₂, hall⟩
      have hy_div : y.val = (y.val / d) * d := by
        have := Nat.div_add_mod y.val d; rw [mul_comm] at this; omega
      have hyq : y.val / d < (toBlocks d w).length := by
        rw [hlen]
        exact Nat.div_lt_of_lt_mul (by
          have := Nat.div_add_mod w.length d
          have hrem : w.length % d < d := Nat.mod_lt _ hd
          nlinarith)
      let jb : Fin (toBlocks d w).length := ⟨y.val / d, hyq⟩
      have hy_eq : y.val = jb.val * d := hy_div
      have hjb_lt : jb < b := by
        refine Fin.lt_def.mpr ?_
        have h1 := Fin.lt_def.mp hyx
        rw [hxb, hy_eq] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      refine ⟨jb, hjb_lt,
        (ih2 hpure.2 v (Fin.last k) (Fin.snoc xs y) jb (by simpa using hy_eq)).mp hφ₂, ?_⟩
      intro kb hjbk hkbb
      have hkb_lt : kb.val * d < w.length := by
        have h1 : kb.val * d < b.val * d := Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hkbb) hd
        omega
      let z : Fin w.length := ⟨kb.val * d, hkb_lt⟩
      have hz_bs : z.val % d = 0 ∧ z.val + d ≤ w.length := by
        refine ⟨Nat.mul_mod_left kb.val d, ?_⟩
        have h1 : (kb.val + 1) * d ≤ (w.length / d) * d :=
          Nat.mul_le_mul_right d (by rw [← hlen]; exact kb.isLt)
        have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self w.length d
        dsimp only [z]; linarith
      have hyz : y < z := by
        refine Fin.lt_def.mpr ?_
        rw [hy_eq]; exact Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hjbk) hd
      have hzx : z < xs x := by
        refine Fin.lt_def.mpr ?_
        rw [hxb]; exact Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hkbb) hd
      have hφ₁ := hall z ⟨hz_bs, hyz, hzx⟩
      exact (ih1 hpure.1 v (Fin.last (k + 1)) (Fin.snoc (Fin.snoc xs y) z) kb (by simp [z])).mp hφ₁
    · rintro ⟨jb, hjbb, hφ₂, hall⟩
      have hy_lt : jb.val * d < w.length := by
        have h1 : jb.val * d < b.val * d := Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hjbb) hd
        omega
      let y : Fin w.length := ⟨jb.val * d, hy_lt⟩
      have hy_bs : y.val % d = 0 ∧ y.val + d ≤ w.length := by
        refine ⟨Nat.mul_mod_left jb.val d, ?_⟩
        have h1 : (jb.val + 1) * d ≤ (w.length / d) * d :=
          Nat.mul_le_mul_right d (by rw [← hlen]; exact jb.isLt)
        have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self w.length d
        dsimp only [y]; linarith
      have hyx : y < xs x := by
        refine Fin.lt_def.mpr ?_
        rw [hxb]; exact Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hjbb) hd
      refine ⟨y, ⟨hy_bs, hyx⟩,
        (ih2 hpure.2 v (Fin.last k) (Fin.snoc xs y) jb (by simp [y])).mpr hφ₂, ?_⟩
      rintro z ⟨⟨hzmod, hzle⟩, hyz, hzx⟩
      have hz_div : z.val = (z.val / d) * d := by
        have := Nat.div_add_mod z.val d; rw [mul_comm] at this; omega
      have hzq : z.val / d < (toBlocks d w).length := by
        rw [hlen]
        exact Nat.div_lt_of_lt_mul (by
          have := Nat.div_add_mod w.length d
          have hrem : w.length % d < d := Nat.mod_lt _ hd
          nlinarith)
      let kb : Fin (toBlocks d w).length := ⟨z.val / d, hzq⟩
      have hz_eq : z.val = kb.val * d := hz_div
      have hjbk : jb < kb := by
        refine Fin.lt_def.mpr ?_
        have h1 := Fin.lt_def.mp hyz
        dsimp only [y] at h1; rw [hz_eq] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      have hkbb : kb < b := by
        refine Fin.lt_def.mpr ?_
        have h1 := Fin.lt_def.mp hzx
        rw [hxb, hz_eq] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      exact (ih1 hpure.1 v (Fin.last (k + 1)) (Fin.snoc (Fin.snoc xs y) z) kb
        (by simpa using hz_eq)).mpr (hall kb hjbk hkbb)

/-! ### Part 3: Straubing's Theorem and Corollary 1 -/

/-- **Straubing's theorem** (`main.tex:587-591`): every regular language over `Bool` in `AC⁰` is
definable in `FO[Mod]` (first-order logic with modular unary numerical predicates). -/
theorem regular_inter_AC0_subset_foModDefinable {L : Language Bool}
    (hreg : L.IsRegular) (hac0 : L ∈ AC0) :
    FOModDefinable L := by
  classical
  have _ : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  have _ : Fintype L.SyntacticMonoid := Fintype.ofFinite L.SyntacticMonoid
  obtain ⟨d, hd, hidem⟩ := exists_idempotent_lenSet L
  have _ : Fintype (BlockMon L d hidem) := Fintype.ofFinite _
  have hap : IsAperiodicMonoid (BlockMon L d hidem) := isAperiodicMonoid_blockMon hac0 hd hidem
  let homB : FreeMonoid (Fin d → Bool) →* BlockMon L d hidem :=
    FreeMonoid.lift fun blk =>
      ⟨some ⟨L.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn blk)),
        mem_lenSet.mpr ⟨List.ofFn blk, by simp, rfl⟩⟩⟩
  let toSyn : BlockMon L d hidem → L.SyntacticMonoid := fun m =>
    match m.val with
    | none => 1
    | some a => a.1
  have htoSyn_hom : ∀ bls : List (Fin d → Bool),
      toSyn (homB (FreeMonoid.ofList bls)) =
        L.homSyntacticMonoid (FreeMonoid.ofList (bls.map List.ofFn).flatten) := by
    intro bls
    induction bls with
    | nil =>
      change toSyn 1 = 1
      rfl
    | cons b t ih =>
      have hmul : FreeMonoid.ofList (b :: t) = FreeMonoid.of b * FreeMonoid.ofList t := rfl
      rw [hmul, map_mul, List.map_cons, List.flatten_cons, FreeMonoid.ofList_append, map_mul, ← ih]
      change toSyn (homB (FreeMonoid.of b) * homB (FreeMonoid.ofList t)) = _
      rcases ht : homB (FreeMonoid.ofList t) with ⟨_ | a⟩
      · change L.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn b)) =
          L.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn b)) * 1
        simp
      · rfl
  have hex_ltl : ∀ m : BlockMon L d hidem,
      ∃ (b0 : Bool) (φ : PastLTLMod (Fin d → Bool)), φ.IsPurePast ∧
        PastLTLMod.language b0 φ = (homB ∘ FreeMonoid.ofList) ⁻¹' {m} := fun m =>
    aperiodic_monoid_purePastDefinable hap homB {m}
  choose bM φM hφM_pure hφM_lang using hex_ltl
  let shortSent (r : Fin d) (t : Fin r.val → Bool) : (wordMonLanguage Bool).Sentence :=
    if _ : r.val = 0 then
      (FirstOrder.Language.BoundedFormula.falsum : WBF 1).all
    else
      wEx (wAnd
        ((wNot (wLt (Fin.last 1) (0 : Fin 1).castSucc)).all)
        (wAnd
          (wEx (wAnd (wDist (r.val - 1) (0 : Fin 1).castSucc (Fin.last 1))
            ((wNot (wLt (Fin.last 1).castSucc (Fin.last 2))).all)))
          (wAllList ((List.finRange r.val).map fun j => wAtOffset j.val (t j) (0 : Fin 1)))))
  have hisMod_short : ∀ (r : Fin d) (t : Fin r.val → Bool),
      WordMonFormula.IsMod (shortSent r t) := by
    intro r t
    dsimp only [shortSent]
    split_ifs
    · trivial
    · refine isMod_wEx (isMod_wAnd (isMod_wNot (isMod_wLt _ _)) (isMod_wAnd
        (isMod_wEx (isMod_wAnd (isMod_wDist _ _ _) (isMod_wNot (isMod_wLt _ _))))
        (isMod_wAllList fun χ hχ => ?_)))
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hχ
      exact isMod_wAtOffset j.val (t j) _
  have hreal_short : ∀ (w : List Bool) (r : Fin d) (t : Fin r.val → Bool),
      (let _ := wordMonStructure w; (shortSent r t).Realize (Fin w.length)) ↔
        w = List.ofFn t := by
    intro w r t
    dsimp only [shortSent]
    split_ifs with hr
    · change (∀ _ : Fin w.length, False) ↔ w = List.ofFn t
      constructor
      · intro h
        have hlen : w.length = 0 := by
          by_contra hne; exact h ⟨0, Nat.pos_of_ne_zero hne⟩
        exact List.ext_getElem (by simp [hlen, hr]) (fun i hi _ => by omega)
      · intro hw i
        have hi := i.isLt
        have hlen : w.length = 0 := by rw [hw, List.length_ofFn, hr]
        omega
    · have hsnoc0 : ∀ z : Fin w.length, (Fin.snoc default z : Fin 1 → Fin w.length) 0 = z :=
        fun z => by simp [Fin.snoc]
      simp only [Sentence.Realize, Formula.Realize, realize_wEx, realize_wAnd,
        FirstOrder.Language.BoundedFormula.realize_all, realize_wNot, realize_wLt, realize_wDist,
        realize_wAllList, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, realize_wAtOffset, Fin.snoc_castSucc, Fin.snoc_last, hsnoc0]
      constructor
      · rintro ⟨x0, hx0_min, ⟨xlast, hxlast_d, hxlast_max⟩, hlets⟩
        have hx0_val : x0.val = 0 := by
          by_contra hne
          exact hx0_min ⟨0, lt_of_le_of_lt (Nat.zero_le _) x0.isLt⟩
            (Fin.lt_def.mpr (Nat.pos_of_ne_zero hne))
        have hxlast_val : xlast.val = w.length - 1 := by
          by_contra hne
          have hlt : xlast.val + 1 < w.length := by omega
          exact hxlast_max ⟨xlast.val + 1, hlt⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))
        have hwlen : w.length = r.val := by omega
        refine List.ext_getElem (by simp [hwlen]) fun i hi1 hi2 => ?_
        obtain ⟨hb, hlet⟩ := hlets ⟨i, by omega⟩
        rw [List.getElem_ofFn]
        simpa [hx0_val] using hlet
      · intro hw
        have hwlen : w.length = r.val := by rw [hw, List.length_ofFn]
        have hrpos : 0 < w.length := by omega
        refine ⟨⟨0, hrpos⟩, fun z hz => by have := Fin.lt_def.mp hz; dsimp only at this; omega,
          ⟨⟨w.length - 1, by omega⟩, by dsimp; omega,
            fun z hz => by have := Fin.lt_def.mp hz; dsimp only at this; omega⟩,
          fun j => ⟨by dsimp; omega, by
            have : w[j.val]'(by omega) = (List.ofFn t)[j.val]'(by simp) := by simp [hw]
            simpa using this⟩⟩
  let longSent (m : BlockMon L d hidem) (r : Fin d) (t : Fin r.val → Bool) :
      (wordMonLanguage Bool).Sentence :=
    wEx (wAnd
      (wAnd (wBlockStart d (0 : Fin 1)) (trBlock (φM m) (0 : Fin 1)))
      (wAnd
        (wEx (wAnd (wDist (d - 1 + r.val) (0 : Fin 1).castSucc (Fin.last 1))
          ((wNot (wLt (Fin.last 1).castSucc (Fin.last 2))).all)))
        (wAllList ((List.finRange r.val).map fun j => wAtOffset (d + j.val) (t j) (0 : Fin 1)))))
  have hisMod_long : ∀ (m : BlockMon L d hidem) (r : Fin d) (t : Fin r.val → Bool),
      WordMonFormula.IsMod (longSent m r t) := by
    intro m r t
    refine isMod_wEx (isMod_wAnd
      (isMod_wAnd (isMod_wBlockStart hd _) (isMod_trBlock hd (φM m) _))
      (isMod_wAnd
        (isMod_wEx (isMod_wAnd (isMod_wDist _ _ _) (isMod_wNot (isMod_wLt _ _))))
        (isMod_wAllList fun χ hχ => ?_)))
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hχ
    exact isMod_wAtOffset (d + j.val) (t j) _
  have hreal_long : ∀ (w : List Bool) (m : BlockMon L d hidem) (r : Fin d)
      (t : Fin r.val → Bool),
      (let _ := wordMonStructure w; (longSent m r t).Realize (Fin w.length)) ↔
        (0 < w.length / d ∧ homB (FreeMonoid.ofList (toBlocks d w)) = m ∧
          w.drop ((w.length / d) * d) = List.ofFn t) := by
    intro w m r t
    have hsnoc0 : ∀ z : Fin w.length, (Fin.snoc default z : Fin 1 → Fin w.length) 0 = z :=
      fun z => by simp [Fin.snoc]
    simp only [longSent, Sentence.Realize, Formula.Realize, realize_wEx, realize_wAnd,
      realize_wBlockStart w hd, realize_wDist, FirstOrder.Language.BoundedFormula.realize_all,
      realize_wNot, realize_wLt, realize_wAllList, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, realize_wAtOffset, Fin.snoc_castSucc,
      Fin.snoc_last, hsnoc0]
    have hlenB : (toBlocks d w).length = w.length / d := toBlocks_length d w
    constructor
    · rintro ⟨xb, ⟨⟨hmod, hle⟩, htr⟩, ⟨xend, hxend_d, hxend_max⟩, htail⟩
      have hxend_val : xend.val = w.length - 1 := by
        by_contra hne
        have hlt : xend.val + 1 < w.length := by omega
        exact hxend_max ⟨xend.val + 1, hlt⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))
      have hwlen_eq : w.length = xb.val + d + r.val := by omega
      have hxb_div : xb.val / d + 1 = w.length / d := by
        have h1 : xb.val = (xb.val / d) * d := by
          have := Nat.div_add_mod xb.val d; rw [mul_comm] at this; omega
        have h2 : w.length = d * (xb.val / d + 1) + r.val := by nlinarith
        conv_rhs => rw [h2]
        rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
      have hqpos : 0 < w.length / d := by rw [← hxb_div]; exact Nat.succ_pos _
      let blast : Fin (toBlocks d w).length := ⟨w.length / d - 1, by omega⟩
      have hxb_eq : xb.val = blast.val * d := by
        dsimp only [blast]
        have h1 : xb.val = (xb.val / d) * d := by
          have := Nat.div_add_mod xb.val d; rw [mul_comm] at this; omega
        have h2 : w.length / d - 1 = xb.val / d := by omega
        rw [h2]; exact h1
      have hφ_eval : (φM m).eval (toBlocks d w) blast :=
        (realize_trBlock hd w (φM m) (hφM_pure m) default (0 : Fin 1) (Fin.snoc default xb) blast
          (by rw [hsnoc0]; exact hxb_eq)).mp htr
      have hhom_m : homB (FreeMonoid.ofList (toBlocks d w)) = m := by
        have hmem : toBlocks d w ∈ PastLTLMod.language (bM m) (φM m) := by
          change (if h0 : (toBlocks d w).length = 0 then bM m = true
            else (φM m).eval (toBlocks d w) ⟨(toBlocks d w).length - 1, by omega⟩)
          have hne0 : (toBlocks d w).length ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          have hidx_eq : (⟨(toBlocks d w).length - 1, by omega⟩ : Fin (toBlocks d w).length) =
              blast := Fin.ext (by dsimp [blast]; omega)
          rwa [hidx_eq]
        rw [hφM_lang m] at hmem
        exact hmem
      refine ⟨hqpos, hhom_m, ?_⟩
      have hqd_eq : (w.length / d) * d = xb.val + d := by
        have := Nat.div_add_mod xb.val d
        nlinarith
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
      rw [List.getElem_drop, List.getElem_ofFn]
      obtain ⟨hb, hlet⟩ := htail ⟨j, by simpa using hj2⟩
      simpa [hqd_eq, add_assoc] using hlet
    · rintro ⟨hqpos, hhom_m, htail⟩
      have htail_len : w.length - (w.length / d) * d = r.val := by
        have := congrArg List.length htail
        simpa using this
      have hqd_le : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self w.length d
      let blast : Fin (toBlocks d w).length := ⟨w.length / d - 1, by omega⟩
      have hxb_lt : blast.val * d < w.length := by
        have h1 : (blast.val + 1) * d = (w.length / d) * d := by
          dsimp only [blast]; rw [Nat.sub_add_cancel hqpos]
        nlinarith
      let xb : Fin w.length := ⟨blast.val * d, hxb_lt⟩
      have hxb_plus : xb.val + d = (w.length / d) * d := by
        dsimp only [xb, blast]; rw [Nat.sub_mul, one_mul]
        have : d ≤ (w.length / d) * d := Nat.le_mul_of_pos_left d hqpos
        omega
      have hφ_eval : (φM m).eval (toBlocks d w) blast := by
        have hmem : toBlocks d w ∈ (homB ∘ FreeMonoid.ofList) ⁻¹' {m} := hhom_m
        rw [← hφM_lang m] at hmem
        change (if h0 : (toBlocks d w).length = 0 then bM m = true
          else (φM m).eval (toBlocks d w) ⟨(toBlocks d w).length - 1, by omega⟩) at hmem
        have hne0 : (toBlocks d w).length ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte] at hmem
        have hidx_eq : (⟨(toBlocks d w).length - 1, by omega⟩ : Fin (toBlocks d w).length) =
            blast := Fin.ext (by dsimp [blast]; omega)
        rwa [hidx_eq] at hmem
      refine ⟨xb, ⟨⟨Nat.mul_mod_left _ d, by omega⟩,
        (realize_trBlock hd w (φM m) (hφM_pure m) default (0 : Fin 1) (Fin.snoc default xb) blast
          (by rw [hsnoc0])).mpr hφ_eval⟩,
        ⟨⟨w.length - 1, by omega⟩, by dsimp; omega,
          fun z hz => by have := Fin.lt_def.mp hz; dsimp only at this; omega⟩, ?_⟩
      intro j
      refine ⟨by omega, ?_⟩
      have hj_get : (w.drop ((w.length / d) * d))[j.val]'(by simp; omega) =
          (List.ofFn t)[j.val]'(by simp) := by simp [htail]
      rw [List.getElem_drop, List.getElem_ofFn] at hj_get
      simpa [← hxb_plus, add_assoc] using hj_get
  let acceptShort : List (wordMonLanguage Bool).Sentence :=
    (Finset.univ : Finset (Σ r : Fin d, Fin r.val → Bool)).toList.filterMap fun p =>
      if List.ofFn p.2 ∈ L then some (shortSent p.1 p.2) else none
  let acceptLong : List (wordMonLanguage Bool).Sentence :=
    (Finset.univ : Finset (BlockMon L d hidem × Σ r : Fin d, Fin r.val → Bool)).toList.filterMap
      fun p =>
        if ∃ w0 : List Bool, w0 ∈ L ∧
            L.homSyntacticMonoid (FreeMonoid.ofList w0) =
              toSyn p.1 * L.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn p.2.2)) then
          some (longSent p.1 p.2.1 p.2.2)
        else none
  let sent : (wordMonLanguage Bool).Sentence := wOr (wAnyList acceptShort) (wAnyList acceptLong)
  refine ⟨sent, ?_, ?_⟩
  · refine isMod_wOr (isMod_wAnyList fun χ hχ => ?_) (isMod_wAnyList fun χ hχ => ?_)
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hχ
      split_ifs at hp
      · cases hp; exact hisMod_short p.1 p.2
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hχ
      split_ifs at hp
      · cases hp; exact hisMod_long p.1 p.2.1 p.2.2
  · ext w
    change (let _ := wordMonStructure w; sent.Realize (Fin w.length)) ↔ w ∈ L
    simp only [sent, Sentence.Realize, Formula.Realize, realize_wOr, realize_wAnyList]
    have hmem_short : (∃ φ ∈ acceptShort,
        (let _ := wordMonStructure w; φ.Realize (Fin w.length))) ↔
        (w.length < d ∧ w ∈ L) := by
      simp only [acceptShort, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨⟨r, t⟩, hp⟩, hreal⟩
        split_ifs at hp with htL
        cases hp
        have hw := (hreal_short w r t).mp hreal
        rw [hw]; exact ⟨by simp [r.isLt], htL⟩
      · rintro ⟨hlt, hwL⟩
        let r : Fin d := ⟨w.length, hlt⟩
        let t : Fin r.val → Bool := fun i => w[i.val]'i.isLt
        have hwt : w = List.ofFn t := by
          refine List.ext_getElem (by simp [r]) fun i hi1 hi2 => by simp [t]
        refine ⟨shortSent r t, ⟨⟨r, t⟩, ?_⟩, (hreal_short w r t).mpr hwt⟩
        simp [← hwt, hwL]
    have hmem_long : (∃ φ ∈ acceptLong,
        (let _ := wordMonStructure w; φ.Realize (Fin w.length))) ↔
        (d ≤ w.length ∧ w ∈ L) := by
      simp only [acceptLong, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
      have hsyn_w : L.homSyntacticMonoid (FreeMonoid.ofList w) =
          toSyn (homB (FreeMonoid.ofList (toBlocks d w))) *
            L.homSyntacticMonoid (FreeMonoid.ofList (w.drop ((w.length / d) * d))) := by
        rw [htoSyn_hom, ← map_mul, ← FreeMonoid.ofList_append, flatten_toBlocks_append_tail d w]
      constructor
      · rintro ⟨_, ⟨⟨m, r, t⟩, hp⟩, hreal⟩
        split_ifs at hp with hex
        cases hp
        obtain ⟨hqpos, hhom_m, htail⟩ := (hreal_long w m r t).mp hreal
        obtain ⟨w0, hw0L, hsyn0⟩ := hex
        have hdw : d ≤ w.length := by
          have := Nat.div_mul_le_self w.length d
          have : d ≤ (w.length / d) * d := Nat.le_mul_of_pos_left d hqpos
          omega
        refine ⟨hdw, ?_⟩
        have heq_syn : L.homSyntacticMonoid (FreeMonoid.ofList w0) =
            L.homSyntacticMonoid (FreeMonoid.ofList w) := by
          rw [hsyn0, hsyn_w, hhom_m, htail]
        have hmc := (Language.homSyntacticMonoid_iff_myhillCongruence.mp heq_syn) [] []
        simp only [List.nil_append, List.append_nil] at hmc
        exact hmc.mp hw0L
      · rintro ⟨hdw, hwL⟩
        have hqpos : 0 < w.length / d := Nat.div_pos hdw hd
        let m := homB (FreeMonoid.ofList (toBlocks d w))
        let rem := w.length % d
        have hrem_lt : rem < d := Nat.mod_lt _ hd
        let r : Fin d := ⟨rem, hrem_lt⟩
        let tail := w.drop ((w.length / d) * d)
        have htail_len : tail.length = rem := by
          have hdiv := Nat.div_add_mod w.length d
          rw [mul_comm] at hdiv
          simp only [tail, List.length_drop, rem]; omega
        let t : Fin r.val → Bool := fun j => tail[j.val]'(by rw [htail_len]; exact j.isLt)
        have htail_eq : tail = List.ofFn t := by
          refine List.ext_getElem (by simp [htail_len, r]) fun i hi1 hi2 => by simp [t]
        refine ⟨longSent m r t, ⟨(m, ⟨r, t⟩), ?_⟩,
          (hreal_long w m r t).mpr ⟨hqpos, rfl, htail_eq⟩⟩
        have hex : ∃ w0 : List Bool, w0 ∈ L ∧
            L.homSyntacticMonoid (FreeMonoid.ofList w0) =
              toSyn m * L.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn t)) :=
          ⟨w, hwL, by rw [hsyn_w, ← htail_eq]⟩
        exact ite_eq_left_iff.mpr fun h => (h hex).elim
    change (∃ φ ∈ acceptShort, (let _ := wordMonStructure w; φ.Realize (Fin w.length))) ∨
      (∃ φ ∈ acceptLong, (let _ := wordMonStructure w; φ.Realize (Fin w.length))) ↔ w ∈ L
    rw [hmem_short, hmem_long]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hlt : w.length < d
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨not_lt.mp hlt, h⟩

/-- **Corollary 1 (`main.tex:579-592`), masked finite-image PE form**: every regular language over
`Bool` in `AC⁰` is recognized by a strict-future-masked rightmost UHAT with finite-image PEs. -/
theorem regular_inter_AC0_subset_rightMaskedUHAT_finitePE {L : Language Bool}
    (hreg : L.IsRegular) (hac0 : L ∈ AC0) :
    InRightMaskedUHAT_FinitePE L :=
  foMon_subset_rightMaskedUHAT_finitePE
    (regular_inter_AC0_subset_foModDefinable hreg hac0).foMonDefinable

/-- **Corollary 1 (`main.tex:579-592`)**: every regular language over `Bool` in `AC⁰` is recognized
by an unmasked UHAT with PEs. -/
theorem regular_inter_AC0_subset_uhat_PE {L : Language Bool}
    (hreg : L.IsRegular) (hac0 : L ∈ AC0) :
    InUHAT_PE L :=
  foMon_subset_uhat_PE
    (regular_inter_AC0_subset_foModDefinable hreg hac0).foMonDefinable

end Papers.arxiv_2509_24024
