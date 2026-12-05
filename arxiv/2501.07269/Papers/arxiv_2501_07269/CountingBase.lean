module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.Defs
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Tactic.Ring

/-!
# Base Wreath, `g`-Block Decomposition, Divisible Stabilizer, and Dihedral Action

This module provides the base wreath `wreathId`, the contiguous `g`-block partition of `ZMod n`
for `g ∣ n`, the stabilizer isomorphism and cardinality formulas in the divisible case `k ∣ n`,
complementation invariance `card_wreath_compl_eq`, and the dihedral permutation representation
`dihedralToPermZMod`.

## Main declarations

* `wreathId`, `wreathId_def`, `wreathId_val`, `dvd_pos_of_neZero`, `div_pos_of_dvd`: the base
  wreath `\mathcal{F}_{\mathrm{id}}` and positivity helpers for divisors of `n`.
* `gBlock`, `gBlock_def`, `blockEquiv`, `blockEquiv_fst_eq_iff`, `mem_wreathId_iff`,
  `cyclicShiftBlock_k_eq_biUnion_gBlock`, `gBlock_subset_cyclicShiftBlock_iff`:
  `g`-block partition of `ZMod n` and `g`-block union description of `wreathId`.
* `stabilizerMulEquivOfDvd`, `card_stabilizer_wreathId_of_dvd`, `card_wreath_mul_of_dvd`,
  `card_wreath_of_dvd`: divisible-case stabilizer isomorphism `S_k \wr S_{n/k}` and counts.
* `card_wreath_compl_eq`: complementation invariance `#(Wreath n (n - k)) = #(Wreath n k)`.
* `dihedralToPermZMod`, `dihedralToPermZMod_r`, `dihedralToPermZMod_sr`,
  `dihedralToPermZMod_injective`, `mem_range_dihedralToPermZMod_iff`,
  `instMulActionDihedralZMod`: faithful dihedral action on `ZMod m` (`3 ≤ m`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 1
(line 170) and Section 2 (lines 221–222).

## Formalization Notes

None in this module. (The `(4, 3)` erratum for `k ∤ n` with `k > n / 2` is handled in
`Counting` and `CountingLambda`.)
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

/-! ### 1. Base Wreath and Contiguous `g`-Block Partition -/

/-- The base `(n, k)`-wreath `\mathcal{F}_{\mathrm{id}} = wreathObj n k 1`. -/
def wreathId (n k : ℕ) [NeZero n] : Wreath n k := wreathObj n k 1

/-- Definitional unfolding of `wreathId`. -/
theorem wreathId_def (n k : ℕ) [NeZero n] : wreathId n k = wreathObj n k 1 := (rfl)

@[simp]
theorem wreathId_val (n k : ℕ) [NeZero n] : (wreathId n k).val = Finset.wreath n k 1 :=
  wreathObj_val n k 1

/-- If `g ∣ n` and `n ≠ 0`, then `0 < g`. -/
theorem dvd_pos_of_neZero {n g : ℕ} [NeZero n] (hg : g ∣ n) : 0 < g :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    exact NeZero.ne n (zero_dvd_iff.mp hg)

/-- If `g ∣ n` and `n ≠ 0`, then `0 < n / g`. -/
theorem div_pos_of_dvd {n g : ℕ} [NeZero n] (hg : g ∣ n) : 0 < n / g :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hg) (dvd_pos_of_neZero hg)

private def zmodEquivFin (m : ℕ) [NeZero m] : ZMod m ≃ Fin m where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.1 : ZMod m)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)

private lemma zmodEquivFin_symm_apply {m : ℕ} [NeZero m] (i : Fin m) :
    (zmodEquivFin m).symm i = (i.1 : ZMod m) := rfl

/-- The `j`-th contiguous `g`-block `P_j = cyclicShiftBlock n g (j.val * g)` in `ZMod n`. -/
def gBlock (n g : ℕ) (j : ZMod (n / g)) : Finset (ZMod n) :=
  Finset.cyclicShiftBlock n g ((j.val : ZMod n) * (g : ZMod n))

/-- Definitional unfolding of `gBlock`. -/
theorem gBlock_def (n g : ℕ) (j : ZMod (n / g)) :
    gBlock n g j = Finset.cyclicShiftBlock n g ((j.val : ZMod n) * (g : ZMod n)) := (rfl)

/-- Cardinality of a `g`-block `gBlock n g j` when `g ≤ n`. -/
@[simp]
theorem card_gBlock {n g : ℕ} (hg : g ≤ n) (j : ZMod (n / g)) : #(gBlock n g j) = g := by
  rw [gBlock_def, Finset.card_cyclicShiftBlock hg]

/-- Canonical product equivalence `ZMod n ≃ ZMod (n / g) × Fin g` partitioning `ZMod n` into
contiguous `g`-blocks whenever `g ∣ n` (`[NeZero n]`). -/
def blockEquiv (n g : ℕ) [NeZero n] (hg : g ∣ n) : ZMod n ≃ ZMod (n / g) × Fin g :=
  let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
  { toFun := fun x ↦
      ((((x - 1).val / g : ℕ) : ZMod (n / g)),
        ⟨(x - 1).val % g, Nat.mod_lt _ (dvd_pos_of_neZero hg)⟩)
    invFun := fun p ↦ (p.1.val : ZMod n) * (g : ZMod n) + ((p.2.1 + 1 : ℕ) : ZMod n)
    left_inv := fun x ↦ by
      have hg_pos : 0 < g := dvd_pos_of_neZero hg
      have hm : n / g * g = n := Nat.div_mul_cancel hg
      have hdiv_lt : (x - 1).val / g < n / g := by
        rw [Nat.div_lt_iff_lt_mul hg_pos, hm]
        exact ZMod.val_lt (x - 1)
      dsimp only
      rw [ZMod.val_natCast_of_lt hdiv_lt]
      have hdm : ((x - 1).val / g * g + (x - 1).val % g : ℕ) = (x - 1).val :=
        Nat.div_add_mod' ((x - 1).val) g
      have hsum : ((x - 1).val / g : ZMod n) * (g : ZMod n) +
          (((x - 1).val % g + 1 : ℕ) : ZMod n) = ((x - 1).val : ZMod n) + 1 := by
        calc
          ((x - 1).val / g : ZMod n) * (g : ZMod n) + (((x - 1).val % g + 1 : ℕ) : ZMod n)
              = (((x - 1).val / g * g + (x - 1).val % g : ℕ) : ZMod n) + 1 := by
                push_cast; ring
          _ = ((x - 1).val : ZMod n) + 1 := by rw [hdm]
      rw [hsum, ZMod.natCast_zmod_val (x - 1), sub_add_cancel]
    right_inv := fun p ↦ by
      have hg_pos : 0 < g := dvd_pos_of_neZero hg
      have hm : n / g * g = n := Nat.div_mul_cancel hg
      have hp1 : p.1.val < n / g := ZMod.val_lt p.1
      have hlt : p.1.val * g + p.2.1 < n := by
        calc
          p.1.val * g + p.2.1 < p.1.val * g + g := Nat.add_lt_add_left p.2.2 _
          _ = (p.1.val + 1) * g := by ring
          _ ≤ (n / g) * g := Nat.mul_le_mul_right g hp1
          _ = n := hm
      have hsub : (p.1.val : ZMod n) * (g : ZMod n) + ((p.2.1 + 1 : ℕ) : ZMod n) - 1 =
          ((p.1.val * g + p.2.1 : ℕ) : ZMod n) := by
        push_cast; ring
      ext
      · dsimp only
        rw [hsub, ZMod.val_natCast_of_lt hlt, add_comm (p.1.val * g) p.2.1,
          Nat.add_mul_div_right _ _ hg_pos, Nat.div_eq_of_lt p.2.2, zero_add,
          ZMod.natCast_zmod_val]
      · dsimp only
        rw [hsub, ZMod.val_natCast_of_lt hlt, add_comm (p.1.val * g) p.2.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2] }

/-- First-coordinate fiber of `blockEquiv` characterizes membership in `gBlock n g j`. -/
theorem blockEquiv_fst_eq_iff {n g : ℕ} [NeZero n] (hg : g ∣ n)
    (x : ZMod n) (j : ZMod (n / g)) :
    (blockEquiv n g hg x).1 = j ↔ x ∈ gBlock n g j := by
  let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
  constructor
  · intro hj
    have hinv := (blockEquiv n g hg).left_inv x
    dsimp only [blockEquiv, Equiv.coe_fn_mk] at hinv hj ⊢
    rw [hj] at hinv
    rw [← hinv, gBlock_def, Finset.mem_cyclicShiftBlock]
    refine ⟨(x - 1).val % g + 1, ⟨Nat.succ_pos _, Nat.mod_lt _ (dvd_pos_of_neZero hg)⟩, rfl⟩
  · intro hx
    rw [gBlock_def, Finset.mem_cyclicShiftBlock] at hx
    obtain ⟨t, ⟨ht1, htg⟩, rfl⟩ := hx
    have hs : t - 1 < g := by omega
    have hpt : ((j.val : ZMod n) * (g : ZMod n) + (t : ZMod n)) =
        (blockEquiv n g hg).symm (j, ⟨t - 1, hs⟩) := by
      dsimp only [blockEquiv, Equiv.coe_fn_symm_mk]
      rw [Nat.sub_add_cancel ht1]
    rw [hpt, (blockEquiv n g hg).apply_symm_apply]

private lemma zmod_mul_g_eq_mod {n g : ℕ} [NeZero n] (hg : g ∣ n) (a : ℕ) :
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    (((a : ZMod (n / g)).val : ZMod n) * (g : ZMod n)) = ((a * g : ℕ) : ZMod n) := by
  let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
  rw [ZMod.val_natCast (n / g) a]
  have hdiv : a % (n / g) + (n / g) * (a / (n / g)) = a := Nat.mod_add_div a (n / g)
  have hmul : (a % (n / g)) * g + n * (a / (n / g)) = a * g := by
    calc
      (a % (n / g)) * g + n * (a / (n / g))
          = (a % (n / g)) * g + (n / g * g) * (a / (n / g)) := by rw [Nat.div_mul_cancel hg]
      _ = (a % (n / g) + (n / g) * (a / (n / g))) * g := by ring
      _ = a * g := by rw [hdiv]
  have hcast := congrArg (fun z : ℕ ↦ (z : ZMod n)) hmul
  push_cast at hcast ⊢
  simpa [ZMod.natCast_self] using hcast

/-- Characterization of blocks in `(wreathId n k).val` via `ZMod (n / gcd n k)`. -/
theorem mem_wreathId_iff {n k : ℕ} [NeZero n] :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    ∀ B : Finset (ZMod n),
      B ∈ (wreathId n k).val ↔ ∃ j : ZMod (n / g),
        B = Finset.cyclicShiftBlock n k ((j.val : ZMod n) * (g : ZMod n)) := by
  intro g hg _ B
  rw [wreathId_val, Finset.mem_wreath_iff_exists_cyclicShiftBlock]
  have hmap1 : ∀ S : Finset (ZMod n), S.map (1 : Equiv.Perm (ZMod n)).toEmbedding = S := by
    intro S; ext x
    simp only [Finset.mem_map_equiv]
    have h1 : (1 : Equiv.Perm (ZMod n)).symm x = x := rfl
    rw [h1]
  simp only [hmap1]
  constructor
  · rintro ⟨i, rfl⟩
    have hkg : k = (k / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n k)).symm
    refine ⟨((i.val * (k / g) : ℕ) : ZMod (n / g)), ?_⟩
    rw [zmod_mul_g_eq_mod hg]
    congr 1
    have hcast : (((i.val * (k / g)) * g : ℕ) : ZMod n) = i * (k : ZMod n) := by
      calc
        (((i.val * (k / g)) * g : ℕ) : ZMod n)
            = ((i.val * ((k / g) * g) : ℕ) : ZMod n) := by rw [mul_assoc]
        _ = (i.val : ZMod n) * (((k / g) * g : ℕ) : ZMod n) := by push_cast; ring
        _ = i * (k : ZMod n) := by rw [← hkg, ZMod.natCast_zmod_val]
    exact hcast.symm
  · rintro ⟨j, rfl⟩
    have hbez : (g : ℤ) = (n : ℤ) * n.gcdA k + (k : ℤ) * n.gcdB k := Nat.gcd_eq_gcd_ab n k
    have hg_zmod : (g : ZMod n) = (n.gcdB k : ZMod n) * (k : ZMod n) := by
      have hcast := congrArg (fun z : ℤ ↦ (z : ZMod n)) hbez
      push_cast at hcast
      rw [mul_comm (k : ZMod n)] at hcast
      simpa [ZMod.natCast_self] using hcast
    refine ⟨(j.val : ZMod n) * (n.gcdB k : ZMod n), ?_⟩
    rw [hg_zmod, mul_assoc]

/-- Decomposition of a `k`-block of `wreathId n k` as a contiguous union of `k / g` `g`-blocks. -/
theorem cyclicShiftBlock_k_eq_biUnion_gBlock {n k : ℕ} [NeZero n]
    (j : ZMod (n / Nat.gcd n k)) :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    Finset.cyclicShiftBlock n k ((j.val : ZMod n) * (g : ZMod n)) =
      (Finset.range (k / g)).biUnion (fun q ↦ gBlock n g (j + (q : ZMod (n / g)))) := by
  intro g hg _
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hk_eq : (k / g) * g = k := Nat.div_mul_cancel hgk
  have hadd : ∀ q : ℕ, ((j + (q : ZMod (n / g))).val : ZMod n) * (g : ZMod n) =
      (j.val : ZMod n) * (g : ZMod n) + (q : ZMod n) * (g : ZMod n) := fun q ↦ by
    have hjq : j + (q : ZMod (n / g)) = ((j.val + q : ℕ) : ZMod (n / g)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hjq, zmod_mul_g_eq_mod hg]
    push_cast; ring
  ext x
  simp only [Finset.mem_cyclicShiftBlock, Finset.mem_biUnion, Finset.mem_range, gBlock_def]
  constructor
  · rintro ⟨t, ⟨ht1, htk⟩, rfl⟩
    let q := (t - 1) / g
    let s := (t - 1) % g + 1
    have hq : q < k / g := by rw [Nat.div_lt_iff_lt_mul hg_pos, hk_eq]; omega
    refine ⟨q, hq, s, ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt _ hg_pos)⟩, ?_⟩
    rw [hadd q]
    have hdm : q * g + (t - 1) % g = t - 1 := Nat.div_add_mod' (t - 1) g
    have hdm1 : q * g + s = t := by dsimp [s]; omega
    rw [← hdm1]
    push_cast; ring
  · rintro ⟨q, hq, s, ⟨hs1, hsg⟩, rfl⟩
    refine ⟨q * g + s, ⟨by omega, ?_⟩, ?_⟩
    · calc
        q * g + s ≤ q * g + g := Nat.add_le_add_left hsg _
        _ = (q + 1) * g := by ring
        _ ≤ (k / g) * g := Nat.mul_le_mul_right g hq
        _ = k := hk_eq
    · rw [hadd q]
      push_cast; ring

/-- Containment of a `g`-block `gBlock n g u` in the `j`-th `k`-block of `wreathId n k`. -/
theorem gBlock_subset_cyclicShiftBlock_iff {n k : ℕ} [NeZero n]
    (j u : ZMod (n / Nat.gcd n k)) :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    gBlock n g u ⊆ Finset.cyclicShiftBlock n k ((j.val : ZMod n) * (g : ZMod n)) ↔
      ∃ q < k / g, u = j + (q : ZMod (n / g)) := by
  intro g hg _
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  have hg_le_n : g ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hg
  rw [cyclicShiftBlock_k_eq_biUnion_gBlock j]
  constructor
  · intro hsub
    have hu_ne : (gBlock n g u).Nonempty := by
      rw [← Finset.card_pos, card_gBlock hg_le_n]
      exact hg_pos
    obtain ⟨x, hx⟩ := hu_ne
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp (hsub hx)
    rw [Finset.mem_range] at hq
    refine ⟨q, hq, ?_⟩
    rw [← (blockEquiv_fst_eq_iff hg x u).mpr hx, (blockEquiv_fst_eq_iff hg x _).mpr hxq]
  · rintro ⟨q, hq, rfl⟩ x hx
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq, hx⟩

/-! ### 2. Divisible-Case Stabilizer (`k ∣ n`), Cardinality, and Dihedral Action -/

private lemma mem_wreathId_of_dvd {n k : ℕ} [NeZero n] (hdvd : k ∣ n) (B : Finset (ZMod n)) :
    B ∈ (wreathId n k).val ↔
      ∃ j : Fin (n / k), B = Finset.cyclicShiftBlock n k ((j.1 : ZMod n) * (k : ZMod n)) := by
  rw [wreathId_val, Finset.mem_wreath_iff_exists_cyclicShiftBlock]
  have hmap1 : ∀ S : Finset (ZMod n), S.map (1 : Equiv.Perm (ZMod n)).toEmbedding = S := by
    intro S; ext x
    simp only [Finset.mem_map_equiv]
    have h1 : (1 : Equiv.Perm (ZMod n)).symm x = x := rfl
    rw [h1]
  simp only [hmap1]
  constructor
  · rintro ⟨i, rfl⟩
    have hm : n / k * k = n := Nat.div_mul_cancel hdvd
    refine ⟨⟨i.val % (n / k), Nat.mod_lt _ (div_pos_of_dvd hdvd)⟩, ?_⟩
    congr 1
    have hdiv : i.val % (n / k) + (n / k) * (i.val / (n / k)) = i.val :=
      Nat.mod_add_div i.val (n / k)
    have hmul : (i.val % (n / k)) * k + n * (i.val / (n / k)) = i.val * k := by
      calc
        (i.val % (n / k)) * k + n * (i.val / (n / k))
            = (i.val % (n / k)) * k + (n / k * k) * (i.val / (n / k)) := by rw [hm]
        _ = (i.val % (n / k) + (n / k) * (i.val / (n / k))) * k := by ring
        _ = i.val * k := by rw [hdiv]
    have hcast := congrArg (fun z : ℕ ↦ (z : ZMod n)) hmul
    push_cast at hcast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
    exact hcast.symm
  · rintro ⟨j, rfl⟩
    exact ⟨(j.1 : ZMod n), rfl⟩

/-- Stabilizer isomorphism in the divisible case `k ∣ n` (`main.tex:221`):
`Stab_{S_n}(\mathcal{F}_{\mathrm{id}}) \cong S_k \wr S_{n/k}`. -/
noncomputable def stabilizerMulEquivOfDvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) :
    MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k) ≃*
      TauCeti.WreathProduct (Equiv.Perm (Fin k)) (Fin (n / k)) := by
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk1
  let _ : NeZero (n / k) := ⟨(div_pos_of_dvd hdvd).ne'⟩
  let e : ZMod n ≃ Fin (n / k) × Fin k :=
    (blockEquiv n k hdvd).trans (Equiv.prodCongr (zmodEquivFin (n / k)) (Equiv.refl (Fin k)))
  let ψ : TauCeti.WreathProduct (Equiv.Perm (Fin k)) (Fin (n / k)) →* Equiv.Perm (ZMod n) :=
    e.permCongrHom.symm.toMonoidHom.comp
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin k)) (Fin (n / k)) (Fin k))
  have hψ_inj : Function.Injective ψ :=
    e.permCongrHom.symm.injective.comp (TauCeti.WreathProduct.imprimitiveToPerm_injective
      (Equiv.Perm (Fin k)) (Fin (n / k)) (Fin k))
  have hP : ∀ (j : Fin (n / k)) (x : ZMod n),
      (e x).1 = j ↔ x ∈ Finset.cyclicShiftBlock n k ((j.1 : ZMod n) * (k : ZMod n)) := by
    intro j x
    change zmodEquivFin (n / k) (blockEquiv n k hdvd x).1 = j ↔ _
    nth_rw 1 [← (zmodEquivFin (n / k)).apply_symm_apply j]
    rw [(zmodEquivFin (n / k)).apply_eq_iff_eq,
      blockEquiv_fst_eq_iff hdvd, gBlock_def, zmodEquivFin_symm_apply,
      ZMod.val_natCast_of_lt j.2]
  have hrange : ψ.range = MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k) := by
    ext σ
    rw [MonoidHom.mem_range, MulAction.mem_stabilizer_iff]
    constructor
    · rintro ⟨w, rfl⟩
      apply Wreath.ext
      rw [smul_wreath_val]
      ext B
      simp only [Finset.mem_image]
      have hmap : ∀ j : Fin (n / k),
          (Finset.cyclicShiftBlock n k ((j.1 : ZMod n) * (k : ZMod n))).map (ψ w).toEmbedding =
            Finset.cyclicShiftBlock n k (((w.right j).1 : ZMod n) * (k : ZMod n)) := by
        intro j
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
          rw [Equiv.toEmbedding_apply, ← hP (w.right j)]
          have h1 : (e (ψ w x)).1 = (e.permCongrHom (ψ w) (e x)).1 := by
            simp [Equiv.permCongrHom, Equiv.permCongr_apply]
          have h2 : e.permCongrHom (ψ w) =
              TauCeti.WreathProduct.imprimitiveToPerm
                (Equiv.Perm (Fin k)) (Fin (n / k)) (Fin k) w :=
            e.permCongrHom.apply_symm_apply _
          rw [h1, h2, TauCeti.WreathProduct.imprimitiveToPerm_apply, (hP j x).mpr hx]
        · rw [Finset.card_map, Finset.card_cyclicShiftBlock hkn, Finset.card_cyclicShiftBlock hkn]
      constructor
      · rintro ⟨A, hA, rfl⟩
        obtain ⟨j, rfl⟩ := (mem_wreathId_of_dvd hdvd A).mp hA
        rw [hmap j]
        exact (mem_wreathId_of_dvd hdvd _).mpr ⟨w.right j, rfl⟩
      · intro hB
        obtain ⟨j, rfl⟩ := (mem_wreathId_of_dvd hdvd B).mp hB
        refine ⟨Finset.cyclicShiftBlock n k (((w.right.symm j).1 : ZMod n) * (k : ZMod n)),
          (mem_wreathId_of_dvd hdvd _).mpr ⟨w.right.symm j, rfl⟩, ?_⟩
        rw [hmap, Equiv.apply_symm_apply]
    · intro hstab
      have hmem : e.permCongrHom σ ∈
          (TauCeti.WreathProduct.imprimitiveToPerm
            (Equiv.Perm (Fin k)) (Fin (n / k)) (Fin k)).range := by
        rw [TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff]
        have hfib : ∀ j : Fin (n / k), ∃ j' : Fin (n / k),
            (Finset.cyclicShiftBlock n k ((j.1 : ZMod n) * (k : ZMod n))).map σ.toEmbedding =
              Finset.cyclicShiftBlock n k ((j'.1 : ZMod n) * (k : ZMod n)) := by
          intro j
          have hm : (Finset.cyclicShiftBlock n k ((j.1 : ZMod n) * (k : ZMod n))).map
              σ.toEmbedding ∈ (wreathId n k).val := by
            rw [← hstab, smul_wreath_val]
            exact Finset.mem_image.mpr ⟨_, (mem_wreathId_of_dvd hdvd _).mpr ⟨j, rfl⟩, rfl⟩
          exact (mem_wreathId_of_dvd hdvd _).mp hm
        let f : Fin (n / k) → Fin (n / k) := fun j ↦ (hfib j).choose
        have hf : ∀ j,
            (Finset.cyclicShiftBlock n k ((j.1 : ZMod n) * (k : ZMod n))).map σ.toEmbedding =
              Finset.cyclicShiftBlock n k (((f j).1 : ZMod n) * (k : ZMod n)) :=
          fun j ↦ (hfib j).choose_spec
        have hfinj : Function.Injective f := by
          intro j₁ j₂ hEq
          have hmap_eq :
              (Finset.cyclicShiftBlock n k ((j₁.1 : ZMod n) * (k : ZMod n))).map σ.toEmbedding =
                (Finset.cyclicShiftBlock n k ((j₂.1 : ZMod n) * (k : ZMod n))).map
                  σ.toEmbedding := by
            rw [hf j₁, hf j₂, hEq]
          have hblk := Finset.map_injective σ.toEmbedding hmap_eq
          have hx : e.symm (j₁, ⟨0, hk1⟩) ∈
              Finset.cyclicShiftBlock n k ((j₁.1 : ZMod n) * (k : ZMod n)) := by
            rw [← hP]; simp
          rw [hblk, ← hP] at hx
          simpa using hx
        let τ : Equiv.Perm (Fin (n / k)) :=
          Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
        refine ⟨τ, fun p ↦ ?_⟩
        have hxe : e.symm p ∈
            Finset.cyclicShiftBlock n k ((p.1.1 : ZMod n) * (k : ZMod n)) := by
          rw [← hP]; simp
        have hmem_map : σ (e.symm p) ∈
            (Finset.cyclicShiftBlock n k ((p.1.1 : ZMod n) * (k : ZMod n))).map σ.toEmbedding :=
          Finset.mem_map.mpr ⟨e.symm p, hxe, rfl⟩
        rw [hf p.1, ← hP] at hmem_map
        simpa [τ, Equiv.permCongrHom] using hmem_map
      obtain ⟨w, hw⟩ := hmem
      refine ⟨w, ?_⟩
      apply e.permCongrHom.injective
      change e.permCongrHom (e.permCongrHom.symm _) = e.permCongrHom σ
      rw [e.permCongrHom.apply_symm_apply, hw]
  exact (MulEquiv.subgroupCongr hrange.symm).trans (MonoidHom.ofInjective hψ_inj).symm

/-- Size of the stabilizer of `wreathId n k` when `k ∣ n` (`main.tex:221`):
`(k!)^{n/k} (n/k)!`. -/
theorem card_stabilizer_wreathId_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) =
      k.factorial ^ (n / k) * (n / k).factorial := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (stabilizerMulEquivOfDvd hk1 hkn hdvd).toEquiv,
    TauCeti.WreathProduct.card, Nat.card_perm]
  simp

/-- Orbit-stabilizer product formula for `#(Wreath n k)` when `k ∣ n` (`main.tex:222`). -/
theorem card_wreath_mul_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) (hdvd : k ∣ n) :
    Fintype.card (Wreath n k) * (k.factorial ^ (n / k) * (n / k).factorial) = n.factorial := by
  classical
  let _ := wreath_mulAction_isPretransitive n k
  have horb : Fintype.card (MulAction.orbit (Equiv.Perm (ZMod n)) (wreathId n k)) =
      Fintype.card (Wreath n k) := by
    rw [MulAction.orbit_eq_univ (Equiv.Perm (ZMod n)) (wreathId n k)]
    simp
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (Equiv.Perm (ZMod n)) (wreathId n k)
  rw [horb, card_stabilizer_wreathId_of_dvd hk1 hkn hdvd, Fintype.card_perm, ZMod.card] at hos
  exact hos

/-- Cardinality of `Wreath n k` when `k ∣ n` (`main.tex:222`):
`n! / ((k!)^{n/k} (n/k)!)`. -/
theorem card_wreath_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) (hdvd : k ∣ n) :
    Fintype.card (Wreath n k) = n.factorial / (k.factorial ^ (n / k) * (n / k).factorial) := by
  have hpos : 0 < k.factorial ^ (n / k) * (n / k).factorial :=
    mul_pos (pow_pos (Nat.factorial_pos k) _) (Nat.factorial_pos _)
  exact (Nat.div_eq_of_eq_mul_left hpos (card_wreath_mul_of_dvd hk1 hkn hdvd).symm).symm

/-- Complementation invariance of wreath cardinality (`main.tex:170`): for `k ≤ n`,
`Fintype.card (Wreath n (n - k)) = Fintype.card (Wreath n k)`. -/
theorem card_wreath_compl_eq {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    Fintype.card (Wreath n (n - k)) = Fintype.card (Wreath n k) :=
  Fintype.card_congr (wreathComplEquiv n k hk).symm

/-- Canonical homomorphism `DihedralGroup m →* Equiv.Perm (ZMod m)` sending `r i ↦ (· - i)`
and `sr i ↦ (i - ·)`. -/
def dihedralToPermZMod (m : ℕ) : DihedralGroup m →* Equiv.Perm (ZMod m) where
  toFun
    | .r i => Equiv.subRight i
    | .sr i =>
      { toFun := fun x ↦ i - x
        invFun := fun x ↦ i - x
        left_inv := fun x ↦ by ring
        right_inv := fun x ↦ by ring }
  map_one' := by
    ext x
    change x - (0 : ZMod m) = x
    simp
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;> ext x <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr] <;> ring

@[simp]
theorem dihedralToPermZMod_r (m : ℕ) (i x : ZMod m) :
    dihedralToPermZMod m (.r i) x = x - i := (rfl)

@[simp]
theorem dihedralToPermZMod_sr (m : ℕ) (i x : ZMod m) :
    dihedralToPermZMod m (.sr i) x = i - x := (rfl)

/-- The dihedral permutation representation on `ZMod m` is faithful whenever `3 ≤ m`. -/
theorem dihedralToPermZMod_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (dihedralToPermZMod m) := by
  let _ : NeZero m := ⟨by omega⟩
  rw [injective_iff_map_eq_one]
  intro g hg
  rcases g with i | i
  · have h0 := congrArg (fun p : Equiv.Perm (ZMod m) ↦ p 0) hg
    simp only [dihedralToPermZMod_r, Equiv.Perm.one_apply, zero_sub, neg_eq_zero] at h0
    rw [h0, DihedralGroup.r_zero]
  · exfalso
    have h0 := congrArg (fun p : Equiv.Perm (ZMod m) ↦ p 0) hg
    have h1 := congrArg (fun p : Equiv.Perm (ZMod m) ↦ p 1) hg
    simp only [dihedralToPermZMod_sr, Equiv.Perm.one_apply, sub_zero] at h0 h1
    subst h0
    have h2 : ((2 : ℕ) : ZMod m) = 0 := by push_cast; linear_combination -h1
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega

/-- Range characterization of `dihedralToPermZMod m`: translations `· + c` and reflections
`c - ·` on `ZMod m`. -/
theorem mem_range_dihedralToPermZMod_iff {m : ℕ} {τ : Equiv.Perm (ZMod m)} :
    τ ∈ (dihedralToPermZMod m).range ↔
      (∃ c : ZMod m, ∀ x, τ x = x + c) ∨ (∃ c : ZMod m, ∀ x, τ x = c - x) := by
  constructor
  · rintro ⟨g, rfl⟩
    rcases g with i | i
    · left; exact ⟨-i, fun x ↦ by simp [sub_eq_add_neg]⟩
    · right; exact ⟨i, fun x ↦ by simp⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨.r (-c), Equiv.ext fun x ↦ by simp [hc x, sub_neg_eq_add]⟩
    · exact ⟨.sr c, Equiv.ext fun x ↦ by simp [hc x]⟩

/-- Scoped action of `DihedralGroup m` on `ZMod m` induced by `dihedralToPermZMod m`. -/
scoped instance instMulActionDihedralZMod (m : ℕ) : MulAction (DihedralGroup m) (ZMod m) :=
  MulAction.compHom (ZMod m) (dihedralToPermZMod m)

end Papers.arxiv_2501_07269
