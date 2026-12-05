module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shamik Ghosh, "Prime Multiple Missing Graphs", arXiv:2501.02529,
https://arxiv.org/abs/2501.02529 (published in Intelligent Computing, CompCom 2025,
LNNS vol. 1423, Springer, 2025, DOI: 10.1007/978-3-031-92602-0_11). Original paper copyright (c)
2025 Shamik Ghosh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_02529.Defs

/-!
# Block Structure of General Prime Multiple Missing Graphs `G(p, n)`

Formalization of the general block decomposition and complete bipartite small-`n` structure of
prime multiple missing graphs `G(p, n)` from Section 7 of Shamik Ghosh, *Prime Multiple Missing
Graphs* (`arXiv:2501.02529`, `PMMG_ArXive_new.tex`).

## Main declarations

* `Papers.arxiv_2501_02529.twoPartPartitions`, `Papers.arxiv_2501_02529.twoPartPartitions_def`,
  `Papers.arxiv_2501_02529.mem_twoPartPartitions_iff`,
  `Papers.arxiv_2501_02529.eta_eq_card_twoPartPartitions`,
  `Papers.arxiv_2501_02529.card_twoPartPartitions_three`,
  `Papers.arxiv_2501_02529.card_twoPartPartitions_five`:
  unordered 2-part positive integer partitions of an odd integer `p`.
* `Papers.arxiv_2501_02529.pmmgIndepSet`, `Papers.arxiv_2501_02529.pmmgIndepX`,
  `Papers.arxiv_2501_02529.pmmgIndepY`,
  `Papers.arxiv_2501_02529.disjoint_pmmgIndepX_pmmgIndepY`,
  `Papers.arxiv_2501_02529.pmmgIndepX_union_pmmgIndepY`,
  `Papers.arxiv_2501_02529.isIndepSet_pmmgIndepSet`,
  `Papers.arxiv_2501_02529.pmmgSpecialPathSet`, `Papers.arxiv_2501_02529.pmmg_block_partition`,
  `Papers.arxiv_2501_02529.induce_pmmgSpecialPathSet_iso_pathGraph`,
  `Papers.arxiv_2501_02529.adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet`,
  `Papers.arxiv_2501_02529.adj_of_mem_pmmgSpecialPathSet_of_ne`:
  general block decomposition of `G(p, n)` into an independent set of multiples of `p` and
  `(p - 1) / 2` induced paths with complete bipartite adjacency across distinct blocks.
* `Papers.arxiv_2501_02529.completeBipartiteEvenGraph`,
  `Papers.arxiv_2501_02529.completeBipartiteEvenGraph_def`,
  `Papers.arxiv_2501_02529.completeBipartiteEvenGraph_adj`,
  `Papers.arxiv_2501_02529.instDecidableRelCompleteBipartiteEvenGraph`,
  `Papers.arxiv_2501_02529.completeBipartiteEvenGraphIsoFin`,
  `Papers.arxiv_2501_02529.nonempty_completeBipartiteEvenGraphIsoFin`,
  `Papers.arxiv_2501_02529.primeMultipleMissingGraph_eq_completeBipartiteEvenGraph`,
  `Papers.arxiv_2501_02529.ediam_completeBipartiteEvenGraph_le_two`:
  complete bipartite graph on `evenVertexSet n`, canonical isomorphism to
  `K_{⌊n/2⌋, ⌈n/2⌉}`, diameter bound `≤ 2`, and identification with `G(p, n)` for
  `2 * n ≤ 3 * p`.

## Source correspondence

* Section 7 (`PMMG_ArXive_new.tex`, lines 953–956): `twoPartPartitions`,
  `eta_eq_card_twoPartPartitions`, `pmmgIndepSet`, `pmmgIndepX`, `pmmgIndepY`,
  `isIndepSet_pmmgIndepSet`, `pmmgSpecialPathSet`, `pmmg_block_partition`,
  `induce_pmmgSpecialPathSet_iso_pathGraph`,
  `adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet`,
  `adj_of_mem_pmmgSpecialPathSet_of_ne`.
* Small-`n` complete bipartite regime (`2 * n ≤ 3 * p`): `completeBipartiteEvenGraph`,
  `completeBipartiteEvenGraphIsoFin`, `nonempty_completeBipartiteEvenGraphIsoFin`,
  `primeMultipleMissingGraph_eq_completeBipartiteEvenGraph`,
  `ediam_completeBipartiteEvenGraph_le_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02529

open SimpleGraph

section GeneralOddPrimeStructure

/-- The finset of unordered 2-part positive integer partitions `s(a, b)` of `p`
(`1 ≤ a`, `1 ≤ b`, `a + b = p`). -/
def twoPartPartitions (p : ℕ) : Finset (Sym2 ℕ) :=
  ((Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter fun ab ↦ ab.1 + ab.2 = p).image
    fun ab ↦ s(ab.1, ab.2)

/-- Definitional expansion of `twoPartPartitions`. -/
theorem twoPartPartitions_def (p : ℕ) :
    twoPartPartitions p =
      ((Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter fun ab ↦ ab.1 + ab.2 = p).image
        fun ab ↦ s(ab.1, ab.2) := rfl

/-- Membership characterization for `twoPartPartitions`. -/
@[simp, grind =]
theorem mem_twoPartPartitions_iff (p a b : ℕ) :
    s(a, b) ∈ twoPartPartitions p ↔ 1 ≤ a ∧ 1 ≤ b ∧ a + b = p := by
  rw [twoPartPartitions_def, Finset.mem_image]
  refine ⟨fun ⟨⟨x, y⟩, hxy, heq⟩ ↦ ?_, fun ⟨ha, hb, hab⟩ ↦ ⟨(a, b), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, by omega⟩,
      Finset.mem_Icc.mpr ⟨hb, by omega⟩⟩, hab⟩, rfl⟩⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hxy
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The number of unordered 2-part positive integer partitions of an odd integer `p`
equals `(p - 1) / 2`. -/
theorem eta_eq_card_twoPartPartitions {p : ℕ} (hodd : Odd p) :
    (twoPartPartitions p).card = (p - 1) / 2 := by
  have himg : twoPartPartitions p = (Finset.Icc 1 ((p - 1) / 2)).image fun r ↦ s(r, p - r) := by
    ext e; induction e using Sym2.ind with | h a b =>
      simp only [mem_twoPartPartitions_iff, Finset.mem_image, Finset.mem_Icc]
      refine ⟨fun ⟨ha, hb, hab⟩ ↦ ?_, fun ⟨r, hr, heq⟩ ↦ ?_⟩
      · have hne : a ≠ b := by rintro rfl; obtain ⟨k, hk⟩ := hodd; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨a, ⟨ha, by omega⟩, by rw [show p - a = b by omega]⟩
        · exact ⟨b, ⟨hb, by omega⟩, by rw [show p - b = a by omega, Sym2.eq_swap]⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [himg, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.coe_Icc, Set.mem_Icc] at hr₁ hr₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- For `p = 3`, there is `1` unordered 2-part positive integer partition. -/
theorem card_twoPartPartitions_three : (twoPartPartitions 3).card = 1 := by
  rw [eta_eq_card_twoPartPartitions (by decide)]

/-- For `p = 5`, there are `2` unordered 2-part positive integer partitions. -/
theorem card_twoPartPartitions_five : (twoPartPartitions 5).card = 2 := by
  rw [eta_eq_card_twoPartPartitions (by decide)]

/-- The independent set of vertices of `G(p, n)` divisible by `p`. -/
def pmmgIndepSet (p n : ℕ) : Set (evenVertexSet n) := { v | v.1 % p = 0 }

/-- Definitional expansion of `pmmgIndepSet`. -/
theorem pmmgIndepSet_def (p n : ℕ) :
    pmmgIndepSet p n = { v : evenVertexSet n | v.1 % p = 0 } := rfl

/-- Membership characterization for `pmmgIndepSet`. -/
@[simp, grind =]
theorem mem_pmmgIndepSet_iff (p n : ℕ) (v : evenVertexSet n) :
    v ∈ pmmgIndepSet p n ↔ v.1 % p = 0 := Iff.rfl

/-- The `X`-part (`x % 4 = 0`) of `pmmgIndepSet`. -/
def pmmgIndepX (p n : ℕ) : Set (evenVertexSet n) := pmmgIndepSet p n ∩ evenPartX n

/-- Definitional expansion of `pmmgIndepX`. -/
theorem pmmgIndepX_def (p n : ℕ) : pmmgIndepX p n = pmmgIndepSet p n ∩ evenPartX n := rfl

/-- Membership characterization for `pmmgIndepX`. -/
@[simp, grind =]
theorem mem_pmmgIndepX_iff (p n : ℕ) (v : evenVertexSet n) :
    v ∈ pmmgIndepX p n ↔ v.1 % p = 0 ∧ v.1 % 4 = 0 := Iff.rfl

/-- The `Y`-part (`y % 4 = 2`) of `pmmgIndepSet`. -/
def pmmgIndepY (p n : ℕ) : Set (evenVertexSet n) := pmmgIndepSet p n ∩ evenPartY n

/-- Definitional expansion of `pmmgIndepY`. -/
theorem pmmgIndepY_def (p n : ℕ) : pmmgIndepY p n = pmmgIndepSet p n ∩ evenPartY n := rfl

/-- Membership characterization for `pmmgIndepY`. -/
@[simp, grind =]
theorem mem_pmmgIndepY_iff (p n : ℕ) (v : evenVertexSet n) :
    v ∈ pmmgIndepY p n ↔ v.1 % p = 0 ∧ v.1 % 4 = 2 := Iff.rfl

/-- The two partite slices `pmmgIndepX p n` and `pmmgIndepY p n` are disjoint. -/
theorem disjoint_pmmgIndepX_pmmgIndepY (p n : ℕ) :
    Disjoint (pmmgIndepX p n) (pmmgIndepY p n) :=
  (disjoint_evenPartX_evenPartY n).mono Set.inter_subset_right Set.inter_subset_right

/-- The union of `pmmgIndepX p n` and `pmmgIndepY p n` equals `pmmgIndepSet p n`. -/
theorem pmmgIndepX_union_pmmgIndepY (p n : ℕ) :
    pmmgIndepX p n ∪ pmmgIndepY p n = pmmgIndepSet p n := by
  rw [pmmgIndepX_def, pmmgIndepY_def, ← Set.inter_union_distrib_left,
    evenPartX_union_evenPartY, Set.inter_univ]

private lemma odd_coprime_two {p : ℕ} (hodd : Odd p) : Nat.Coprime p 2 :=
  Nat.coprime_two_right.mpr hodd

private lemma dvd_div_two_iff_of_even {p x : ℕ} (hodd : Odd p) (hx : Even x) :
    p ∣ x / 2 ↔ p ∣ x := by
  have hx2 : 2 * (x / 2) = x := Nat.mul_div_cancel' hx.two_dvd
  exact ⟨fun h ↦ hx2 ▸ dvd_mul_of_dvd_right h 2,
    fun h ↦ (odd_coprime_two hodd).dvd_of_dvd_mul_left (hx2.symm ▸ h)⟩

/-- For any odd prime `p`, `pmmgIndepSet p n` is an independent set in
`primeMultipleMissingGraph p n`. -/
theorem isIndepSet_pmmgIndepSet {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) (n : ℕ) :
    (primeMultipleMissingGraph p n).IsIndepSet (pmmgIndepSet p n) := by
  intro u hu v hv _ hadj
  rw [mem_pmmgIndepSet_iff] at hu hv; rw [primeMultipleMissingGraph_adj_iff_mod4] at hadj
  have hu_m := (mem_evenVertexSet_iff n u.1).mp u.2
  have hv_m := (mem_evenVertexSet_iff n v.1).mp v.2
  have hp_u : p ∣ u.1 := Nat.dvd_of_mod_eq_zero hu
  have hp_v : p ∣ v.1 := Nat.dvd_of_mod_eq_zero hv
  have hu_ge : 2 * p ≤ u.1 := Nat.le_of_dvd (by omega)
    ((odd_coprime_two hodd).symm.mul_dvd_of_dvd_of_dvd hu_m.1.two_dvd hp_u)
  have hv_ge : 2 * p ≤ v.1 := Nat.le_of_dvd (by omega)
    ((odd_coprime_two hodd).symm.mul_dvd_of_dvd_of_dvd hv_m.1.two_dvd hp_v)
  have hsum_dvd := (dvd_div_two_iff_of_even hodd (hu_m.1.add hv_m.1)).mpr (dvd_add hp_u hp_v)
  exact hadj.2.1 ((isNonTrivialMultiple_iff_dvd_and_lt hp.pos).mpr ⟨hsum_dvd, by omega⟩)

/-- The `r`-th special path vertex set `{ v ∈ evenVertexSet n | v % p = r ∨ v % p = p - r }`. -/
def pmmgSpecialPathSet (p n r : ℕ) : Set (evenVertexSet n) :=
  { v | v.1 % p = r ∨ v.1 % p = p - r }

/-- Definitional expansion of `pmmgSpecialPathSet`. -/
theorem pmmgSpecialPathSet_def (p n r : ℕ) :
    pmmgSpecialPathSet p n r = { v : evenVertexSet n | v.1 % p = r ∨ v.1 % p = p - r } := rfl

/-- Membership characterization for `pmmgSpecialPathSet`. -/
@[simp, grind =]
theorem mem_pmmgSpecialPathSet_iff (p n r : ℕ) (v : evenVertexSet n) :
    v ∈ pmmgSpecialPathSet p n r ↔ v.1 % p = r ∨ v.1 % p = p - r := Iff.rfl

/-- `pmmgIndepSet p n` and `pmmgSpecialPathSet p n r` (`r ∈ Icc 1 ((p - 1) / 2)`) are pairwise
disjoint and partition the vertex set of `G(p, n)`. -/
theorem pmmg_block_partition {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) (n : ℕ) :
    (∀ r ∈ Finset.Icc 1 ((p - 1) / 2), Disjoint (pmmgIndepSet p n) (pmmgSpecialPathSet p n r)) ∧
      (∀ r₁ ∈ Finset.Icc 1 ((p - 1) / 2), ∀ r₂ ∈ Finset.Icc 1 ((p - 1) / 2),
        r₁ ≠ r₂ → Disjoint (pmmgSpecialPathSet p n r₁) (pmmgSpecialPathSet p n r₂)) ∧
      pmmgIndepSet p n ∪ ⋃ r ∈ Finset.Icc 1 ((p - 1) / 2), pmmgSpecialPathSet p n r = Set.univ := by
  have hp3 : 3 ≤ p := hp.odd_iff.mp hodd
  refine ⟨fun r hr ↦ Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_,
    fun r₁ hr₁ r₂ hr₂ hne ↦ Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc] at hr; rw [mem_pmmgIndepSet_iff] at hv1
    rw [mem_pmmgSpecialPathSet_iff] at hv2; omega
  · rw [Finset.mem_Icc] at hr₁ hr₂; rw [mem_pmmgSpecialPathSet_iff] at hv1 hv2; omega
  · ext v; simp only [Set.mem_union, mem_pmmgIndepSet_iff, Set.mem_iUnion, Finset.mem_Icc,
      mem_pmmgSpecialPathSet_iff, Set.mem_univ, iff_true]
    by_cases h0 : v.1 % p = 0
    · exact .inl h0
    · right; have hlt : v.1 % p < p := Nat.mod_lt _ hp.pos
      rcases le_or_gt (v.1 % p) ((p - 1) / 2) with hle | hgt
      · exact ⟨v.1 % p, ⟨by omega, hle⟩, .inl rfl⟩
      · obtain ⟨k, hk⟩ := hodd; exact ⟨p - v.1 % p, ⟨by omega, by omega⟩, .inr (by omega)⟩

private def specialPathBase (p r : ℕ) : ℕ := if Even r then r / 2 else (p - r) / 2

private lemma specialPathBase_spec {p r : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < p) :
    let r₀ := specialPathBase p r
    1 ≤ r₀ ∧ r₀ < p ∧ (((2 * r₀) % p = r ∧ (2 * (p - r₀)) % p = p - r) ∨
      ((2 * r₀) % p = p - r ∧ (2 * (p - r₀)) % p = r)) := by
  have hp3 : 3 ≤ p := hp.odd_iff.mp hodd
  dsimp [specialPathBase]; split_ifs with heven
  · have h2r := Nat.mul_div_cancel' heven.two_dvd
    exact ⟨by obtain ⟨k, hk⟩ := heven; omega, by omega,
      .inl ⟨by rw [h2r, Nat.mod_eq_of_lt (by omega)], by
        rw [show 2 * (p - r / 2) = (p - r) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]⟩⟩
  · have h2pr := Nat.mul_div_cancel' (hodd.tsub_odd (Nat.not_even_iff_odd.mp heven)).two_dvd
    exact ⟨by omega, by omega, .inr ⟨by rw [h2pr, Nat.mod_eq_of_lt (by omega)], by
      rw [show 2 * (p - (p - r) / 2) = r + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]⟩⟩

private lemma mod_eq_of_two_mul_mod_eq {p m k : ℕ} (hodd : Odd p)
    (h : (2 * m) % p = (2 * k) % p) : m % p = k % p := by
  wlog hle : k ≤ m generalizing m k
  · exact (this h.symm (le_of_not_ge hle)).symm
  have hp_pos : 0 < p := by obtain ⟨t, rfl⟩ := hodd; omega
  rw [show 2 * m = 2 * k + 2 * (m - k) by omega, Nat.add_mod] at h
  have hlt1 := Nat.mod_lt (2 * k) hp_pos; have hlt2 := Nat.mod_lt (2 * (m - k)) hp_pos
  have hsub : (2 * (m - k)) % p = 0 := by
    by_cases hsum : (2 * k) % p + (2 * (m - k)) % p < p
    · rw [Nat.mod_eq_of_lt hsum] at h; omega
    · rw [show (2 * k) % p + (2 * (m - k)) % p =
          p + ((2 * k) % p + (2 * (m - k)) % p - p) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
  obtain ⟨d, hd⟩ := (odd_coprime_two hodd).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hsub)
  rw [show m = k + p * d by omega, Nat.add_mul_mod_self_left]

private def specialPathK1 (p r n : ℕ) : ℕ :=
  if 2 * (p - specialPathBase p r) ≤ 2 * n then
    (2 * n - 2 * (p - specialPathBase p r)) / (2 * p) + 1 else 0

private def specialPathK2 (p r n : ℕ) : ℕ :=
  if 2 * specialPathBase p r ≤ 2 * n then (2 * n - 2 * specialPathBase p r) / (2 * p) + 1 else 0

private def specialPathVal (p r : ℕ) (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * specialPathBase p r + 2 * p * z.toNat
  else 2 * (p - specialPathBase p r) + 2 * p * (-z - 1).toNat

private lemma specialPathVal_even {p r : ℕ} (z : ℤ) : Even (specialPathVal p r z) := by
  dsimp [specialPathVal]; split_ifs <;> exact (even_two_mul _).add ((even_two_mul _).mul_right _)

private lemma specialPathVal_pos {p r : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < p) (z : ℤ) : 2 ≤ specialPathVal p r z := by
  obtain ⟨hr0_pos, hr0_lt, _⟩ := specialPathBase_spec hp hodd hr1 hr2
  dsimp [specialPathVal]; split_ifs <;> omega

private lemma specialPathVal_mod_two_mul {p r : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < p) (z : ℤ) :
    (0 ≤ z → specialPathVal p r z % (2 * p) = 2 * specialPathBase p r) ∧
      (z < 0 → specialPathVal p r z % (2 * p) = 2 * (p - specialPathBase p r)) := by
  obtain ⟨hr0_pos, hr0_lt, _⟩ := specialPathBase_spec hp hodd hr1 hr2
  dsimp [specialPathVal]; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · simp only [hz, ↓reduceIte, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  · simp only [not_le.mpr hz, ↓reduceIte, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private lemma specialPathVal_mem_set {p r n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < p) {z : ℤ} (hz_le : specialPathVal p r z ≤ 2 * n) :
    ∃ hmem : specialPathVal p r z ∈ evenVertexSet n,
      (⟨specialPathVal p r z, hmem⟩ : evenVertexSet n) ∈ pmmgSpecialPathSet p n r := by
  refine ⟨⟨specialPathVal_even z, specialPathVal_pos hp hodd hr1 hr2 z, hz_le⟩, ?_⟩
  obtain ⟨_, _, hmod⟩ := specialPathBase_spec hp hodd hr1 hr2
  rw [mem_pmmgSpecialPathSet_iff, ← Nat.mod_mod_of_dvd _ (dvd_mul_left p 2)]
  by_cases hz : 0 ≤ z
  · rw [(specialPathVal_mod_two_mul hp hodd hr1 hr2 z).1 hz]; exact hmod.imp And.left And.left
  · rw [(specialPathVal_mod_two_mul hp hodd hr1 hr2 z).2 (not_le.mp hz)]
    exact hmod.symm.imp And.right And.right

private lemma specialPathVal_inj {p r : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < p) : Function.Injective (specialPathVal p r) := by
  intro z₁ z₂ heq
  obtain ⟨hr0_pos, hr0_lt, _⟩ := specialPathBase_spec hp hodd hr1 hr2
  have hne : 2 * specialPathBase p r ≠ 2 * (p - specialPathBase p r) := by
    obtain ⟨k, hk⟩ := hodd; omega
  have hp2_pos : 0 < 2 * p := by omega
  by_cases h1 : 0 ≤ z₁ <;> by_cases h2 : 0 ≤ z₂
  · dsimp [specialPathVal] at heq; simp only [h1, h2, ↓reduceIte] at heq
    have := Nat.eq_of_mul_eq_mul_left hp2_pos (by omega : 2 * p * z₁.toNat = 2 * p * z₂.toNat)
    omega
  · exact absurd (((specialPathVal_mod_two_mul hp hodd hr1 hr2 z₁).1 h1).symm.trans
      ((congrArg (· % (2 * p)) heq).trans
        ((specialPathVal_mod_two_mul hp hodd hr1 hr2 z₂).2 (not_le.mp h2)))) hne
  · exact absurd (((specialPathVal_mod_two_mul hp hodd hr1 hr2 z₂).1 h2).symm.trans
      ((congrArg (· % (2 * p)) heq.symm).trans
        ((specialPathVal_mod_two_mul hp hodd hr1 hr2 z₁).2 (not_le.mp h1)))) hne
  · dsimp [specialPathVal] at heq; simp only [h1, h2, ↓reduceIte] at heq
    have := Nat.eq_of_mul_eq_mul_left hp2_pos
      (by omega : 2 * p * (-z₁ - 1).toNat = 2 * p * (-z₂ - 1).toNat)
    omega

private lemma exists_specialPathVal_eq {p r n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < p) (v : pmmgSpecialPathSet p n r) :
    ∃ z : ℤ, specialPathVal p r z = v.1.1 := by
  obtain ⟨hr0_pos, hr0_lt, hmod⟩ := specialPathBase_spec hp hodd hr1 hr2
  obtain ⟨m, hm⟩ := ((mem_evenVertexSet_iff n v.1.1).mp v.1.2).1.two_dvd
  have hv_set := (mem_pmmgSpecialPathSet_iff p n r v.1).mp v.2
  have hmod_cases : (2 * m) % p = (2 * specialPathBase p r) % p ∨
      (2 * m) % p = (2 * (p - specialPathBase p r)) % p := by
    rw [← hm]; rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv_set with hvr | hvr <;>
      [exact .inl (hvr.trans h1.symm); exact .inr (hvr.trans h2.symm);
       exact .inr (hvr.trans h2.symm); exact .inl (hvr.trans h1.symm)]
  let q := m / p; have hdiv : p * q + m % p = m := Nat.div_add_mod m p
  rcases hmod_cases with hm_a | hm_b
  · have hm_mod := mod_eq_of_two_mul_mod_eq hodd hm_a; rw [Nat.mod_eq_of_lt hr0_lt] at hm_mod
    refine ⟨(q : ℤ), ?_⟩; dsimp [specialPathVal]
    rw [hm, show m = p * q + specialPathBase p r by rw [← hdiv, hm_mod], Nat.mul_add,
      ← Nat.mul_assoc]; omega
  · have hm_mod := mod_eq_of_two_mul_mod_eq hodd hm_b
    rw [Nat.mod_eq_of_lt (show p - specialPathBase p r < p by omega)] at hm_mod
    have hk : ¬ ((0 : ℤ) ≤ -(q : ℤ) - 1) := by have := Int.natCast_nonneg q; omega
    refine ⟨-(q : ℤ) - 1, ?_⟩; dsimp [specialPathVal]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      show (-(-(q : ℤ) - 1) - 1).toNat = q by
        rw [show -(-(q : ℤ) - 1) - 1 = (q : ℤ) by omega, Int.toNat_natCast],
      hm, show m = p * q + (p - specialPathBase p r) by rw [← hdiv, hm_mod], Nat.mul_add,
      ← Nat.mul_assoc]; omega

private lemma specialPathVal_le_iff {p r n : ℕ} (hp : Nat.Prime p) (z : ℤ) :
    specialPathVal p r z ≤ 2 * n ↔
      -(specialPathK1 p r n : ℤ) ≤ z ∧ z < (specialPathK2 p r n : ℤ) := by
  have hp2 : 0 < 2 * p := by have := hp.pos; omega
  have hcount : ∀ c k : ℕ, c + 2 * p * k ≤ 2 * n ↔
      k < if c ≤ 2 * n then (2 * n - c) / (2 * p) + 1 else 0 := fun c k ↦ by
    split_ifs with hc
    · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp2, Nat.mul_comm k (2 * p)]; omega
    · constructor <;> intro h <;> omega
  dsimp [specialPathVal, specialPathK1, specialPathK2]
  by_cases hz : 0 ≤ z <;> simp only [hz, ↓reduceIte] <;>
    [rw [hcount (2 * specialPathBase p r) z.toNat];
     rw [hcount (2 * (p - specialPathBase p r)) (-z - 1).toNat]] <;> omega

private lemma add_two_mul_mod_four {a p k : ℕ} (hodd : Odd p) :
    (a + 2 * p * k) % 4 = if k % 2 = 0 then a % 4 else (a + 2) % 4 := by
  obtain ⟨t, rfl⟩ := hodd
  have h4 : ∀ x y : ℕ, 2 * x * (y + y) = 4 * (x * y) := fun x y ↦ by
    rw [← Nat.two_mul y, Nat.mul_left_comm, ← Nat.mul_assoc 2 (2 * x) y,
      ← Nat.mul_assoc 2 2 x, show 2 * 2 = 4 from rfl, Nat.mul_assoc]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [show (m + m) % 2 = 0 by omega, ↓reduceIte]; rw [h4, Nat.add_mul_mod_self_left]
  · simp only [show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    rw [show a + 2 * (2 * t + 1) * (2 * m + 1) = (a + 2) + 4 * (t + (2 * t + 1) * m) by
      rw [Nat.mul_add, Nat.mul_one, Nat.two_mul m, h4, Nat.mul_add 4 t]; omega,
      Nat.add_mul_mod_self_left]

private lemma specialPathVal_mod_four {p r : ℕ} (hodd : Odd p) (hr0_le : specialPathBase p r ≤ p)
    (z : ℤ) : specialPathVal p r z % 4 =
      if z % 2 = 0 then (2 * specialPathBase p r) % 4
      else (2 * (p - specialPathBase p r)) % 4 := by
  have hba : (2 * (p - specialPathBase p r) + 2) % 4 = (2 * specialPathBase p r) % 4 := by
    obtain ⟨t, ht⟩ := hodd; omega
  have hab2 : (2 * specialPathBase p r + 2) % 4 = (2 * (p - specialPathBase p r)) % 4 := by
    obtain ⟨t, ht⟩ := hodd; omega
  dsimp [specialPathVal]
  by_cases hz : 0 ≤ z <;> simp only [hz, ↓reduceIte, add_two_mul_mod_four hodd]
  · by_cases he : z.toNat % 2 = 0
    · simp only [he, show z % 2 = 0 by omega, ↓reduceIte]
    · simp only [he, show z % 2 ≠ 0 by omega, ↓reduceIte, hab2]
  · by_cases he : (-z - 1).toNat % 2 = 0
    · simp only [he, show z % 2 ≠ 0 by omega, ↓reduceIte]
    · simp only [he, show z % 2 = 0 by omega, ↓reduceIte, hba]

private lemma dist_add_mul (a c u v : ℕ) : Nat.dist (a + c * u) (a + c * v) = c * Nat.dist u v := by
  wlog hle : u ≤ v generalizing u v
  · rw [Nat.dist_comm, Nat.dist_comm u v]; exact this v u (le_of_not_ge hle)
  rw [Nat.dist_eq_sub_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left c hle) a),
    Nat.dist_eq_sub_of_le hle, Nat.add_sub_add_left, ← Nat.mul_sub]

private lemma specialPathVal_adj_aux {p r : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < p) {z w : ℤ} (hzw : z - w = 1) :
    ¬ isNonTrivialMultiple p ((specialPathVal p r z + specialPathVal p r w) / 2) ∧
      ¬ isNonTrivialMultiple p (Nat.dist (specialPathVal p r z) (specialPathVal p r w) / 2) := by
  obtain ⟨hr0_pos, hr0_lt, _⟩ := specialPathBase_spec hp hodd hr1 hr2
  set a₀ := 2 * specialPathBase p r; set b₀ := 2 * (p - specialPathBase p r)
  have ha_ndvd : ¬ p ∣ a₀ := fun hd ↦ absurd
    (Nat.le_of_dvd hr0_pos ((odd_coprime_two hodd).dvd_of_dvd_mul_left hd)) (by omega)
  have hb_ndvd : ¬ p ∣ b₀ := fun hd ↦ absurd
    (Nat.le_of_dvd (by omega) ((odd_coprime_two hodd).dvd_of_dvd_mul_left hd)) (by omega)
  have hsum_ndvd : ∀ c u v : ℕ, ¬ p ∣ c → ¬ p ∣ (c + 2 * p * u) + (c + 2 * p * v) :=
    fun c u v hc hdvd ↦ hc ((odd_coprime_two hodd).dvd_of_dvd_mul_left
      ((Nat.dvd_add_left (dvd_mul_right p (2 * u + 2 * v))).mp
        (by rwa [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm p 2,
          show 2 * c + (2 * p * u + 2 * p * v) = (c + 2 * p * u) + (c + 2 * p * v) by omega])))
  constructor <;> intro hnm <;> rw [isNonTrivialMultiple_iff_dvd_and_lt hp.pos] at hnm
  · have hdvd := (dvd_div_two_iff_of_even hodd
      ((specialPathVal_even z).add (specialPathVal_even w))).mp hnm.1
    by_cases hw : 0 ≤ w
    · have hz : 0 ≤ z := by omega
      dsimp [specialPathVal] at hdvd; simp only [hz, hw, ↓reduceIte] at hdvd
      exact hsum_ndvd a₀ z.toNat w.toNat ha_ndvd hdvd
    · by_cases hz : 0 ≤ z
      · rw [show z = 0 by omega, show w = -1 by omega] at hnm; dsimp [specialPathVal] at hnm; omega
      · dsimp [specialPathVal] at hdvd; simp only [hz, hw, ↓reduceIte] at hdvd
        exact hsum_ndvd b₀ (-z - 1).toNat (-w - 1).toNat hb_ndvd hdvd
  · by_cases hw : 0 ≤ w
    · have hz : 0 ≤ z := by omega
      have hd_eq : Nat.dist (specialPathVal p r z) (specialPathVal p r w) / 2 = p := by
        dsimp [specialPathVal]; simp only [hz, hw, ↓reduceIte]
        rw [dist_add_mul, Nat.dist_eq_sub_of_le_right (by omega),
          show z.toNat - w.toNat = 1 by omega, Nat.mul_one, Nat.mul_div_right _ (by decide)]
      omega
    · by_cases hz : 0 ≤ z
      · have : Nat.dist (specialPathVal p r z) (specialPathVal p r w) / 2 < p := by
          rw [show z = 0 by omega, show w = -1 by omega]; dsimp [specialPathVal]
          rcases le_total a₀ b₀ with hle | hle <;>
            [rw [Nat.dist_eq_sub_of_le hle]; rw [Nat.dist_eq_sub_of_le_right hle]] <;> omega
        omega
      · have hd_eq : Nat.dist (specialPathVal p r z) (specialPathVal p r w) / 2 = p := by
          dsimp [specialPathVal]; simp only [hz, hw, ↓reduceIte]
          rw [dist_add_mul, Nat.dist_eq_sub_of_le (by omega),
            show (-w - 1).toNat - (-z - 1).toNat = 1 by omega, Nat.mul_one,
            Nat.mul_div_right _ (by decide)]
        omega

private lemma specialPathVal_adj_iff {p r : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < p) (z w : ℤ) :
    ((specialPathVal p r z + specialPathVal p r w) % 4 = 2 ∧
      ¬ isNonTrivialMultiple p ((specialPathVal p r z + specialPathVal p r w) / 2) ∧
      ¬ isNonTrivialMultiple p (Nat.dist (specialPathVal p r z) (specialPathVal p r w) / 2)) ↔
      (z - w = 1 ∨ w - z = 1) := by
  obtain ⟨_, hr0_lt, _⟩ := specialPathBase_spec hp hodd hr1 hr2
  set a₀ := 2 * specialPathBase p r; set b₀ := 2 * (p - specialPathBase p r)
  have hmod4_iff : ∀ u v : ℤ,
      (specialPathVal p r u + specialPathVal p r v) % 4 = 2 ↔ u % 2 ≠ v % 2 := fun u v ↦ by
    rw [Nat.add_mod, specialPathVal_mod_four hodd hr0_lt.le u,
      specialPathVal_mod_four hodd hr0_lt.le v]
    have hab : a₀ % 4 + b₀ % 4 = 2 := by obtain ⟨t, ht⟩ := hodd; dsimp [a₀, b₀]; omega
    by_cases hu : u % 2 = 0 <;> by_cases hv : v % 2 = 0 <;> simp [hu, hv] <;> omega
  have hsum_opp : ∀ u v : ℕ, ((a₀ + 2 * p * u) + (b₀ + 2 * p * v)) / 2 = p * (1 + u + v) :=
    fun u v ↦ by
      rw [show (a₀ + 2 * p * u) + (b₀ + 2 * p * v) = 2 * (p * (1 + u + v)) by
        rw [show p * (1 + u + v) = p + p * u + p * v by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one],
          Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]; omega,
        Nat.mul_div_right _ (by decide)]
  refine ⟨fun ⟨hm4, hsum_nm, hdist_nm⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hpar := (hmod4_iff z w).mp hm4
    have hdist_mul_one : ∀ u v : ℕ, (u : ℤ) % 2 ≠ (v : ℤ) % 2 →
        ¬ isNonTrivialMultiple p (p * Nat.dist u v) → Nat.dist u v = 1 := fun u v huv hnm ↦ by
      have hne : u ≠ v := fun h ↦ huv (by rw [h])
      have hpos : 1 ≤ Nat.dist u v := by
        rcases lt_trichotomy u v with hlt | heq | hgt
        · rw [Nat.dist_eq_sub_of_le hlt.le]; omega
        · exact absurd heq hne
        · rw [Nat.dist_eq_sub_of_le_right hgt.le]; omega
      have hle1 : Nat.dist u v ≤ 1 := by by_contra! hgt; exact hnm ⟨Nat.dist u v, hgt, rfl⟩
      omega
    by_cases hz : 0 ≤ z <;> by_cases hw : 0 ≤ w
    · have hdist_eq : Nat.dist (specialPathVal p r z) (specialPathVal p r w) / 2 =
          p * Nat.dist z.toNat w.toNat := by
        dsimp [specialPathVal]; simp only [hz, hw, ↓reduceIte]
        rw [dist_add_mul, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
      have hd1 := hdist_mul_one z.toNat w.toNat (by omega) (hdist_eq ▸ hdist_nm)
      rcases le_total z.toNat w.toNat with hle | hle <;>
        [rw [Nat.dist_eq_sub_of_le hle] at hd1; rw [Nat.dist_eq_sub_of_le_right hle] at hd1] <;>
        omega
    · have hsum_eq : (specialPathVal p r z + specialPathVal p r w) / 2 =
          p * (1 + z.toNat + (-w - 1).toNat) := by
        dsimp [specialPathVal]; simp only [hz, hw, ↓reduceIte]; exact hsum_opp _ _
      have : 1 + z.toNat + (-w - 1).toNat ≤ 1 := by
        by_contra! hgt; exact hsum_nm ⟨_, hgt, hsum_eq⟩
      omega
    · have hsum_eq : (specialPathVal p r z + specialPathVal p r w) / 2 =
          p * (1 + w.toNat + (-z - 1).toNat) := by
        dsimp [specialPathVal]; simp only [hz, hw, ↓reduceIte]; rw [add_comm]; exact hsum_opp _ _
      have : 1 + w.toNat + (-z - 1).toNat ≤ 1 := by
        by_contra! hgt; exact hsum_nm ⟨_, hgt, hsum_eq⟩
      omega
    · have hdist_eq : Nat.dist (specialPathVal p r z) (specialPathVal p r w) / 2 =
          p * Nat.dist (-z - 1).toNat (-w - 1).toNat := by
        dsimp [specialPathVal]; simp only [hz, hw, ↓reduceIte]
        rw [dist_add_mul, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
      have hd1 := hdist_mul_one (-z - 1).toNat (-w - 1).toNat (by omega) (hdist_eq ▸ hdist_nm)
      rcases le_total (-z - 1).toNat (-w - 1).toNat with hle | hle <;>
        [rw [Nat.dist_eq_sub_of_le hle] at hd1; rw [Nat.dist_eq_sub_of_le_right hle] at hd1] <;>
        omega
  · rcases h with hzw | hwz
    · have haux := specialPathVal_adj_aux hp hodd hr1 hr2 hzw
      exact ⟨(hmod4_iff z w).mpr (by omega), haux.1, haux.2⟩
    · have haux := specialPathVal_adj_aux hp hodd hr1 hr2 hwz
      rw [add_comm, Nat.dist_comm]; exact ⟨(hmod4_iff w z).mpr (by omega), haux.1, haux.2⟩

private noncomputable def specialPathIsoFin {p r n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < p) :
    ((primeMultipleMissingGraph p n).induce (pmmgSpecialPathSet p n r)) ≃g
      pathGraph (specialPathK1 p r n + specialPathK2 p r n) := by
  classical
  let k₁ := specialPathK1 p r n; let k₂ := specialPathK2 p r n
  let toPath : Fin (k₁ + k₂) → pmmgSpecialPathSet p n r := fun i ↦
    let z : ℤ := (i.val : ℤ) - (k₁ : ℤ)
    let h := specialPathVal_mem_set hp hodd hr1 hr2 ((specialPathVal_le_iff hp z).mpr ⟨by omega,
      by omega⟩)
    ⟨⟨specialPathVal p r z, h.1⟩, h.2⟩
  have hbij : Function.Bijective toPath := ⟨fun i j hij ↦ Fin.ext (by
      have := specialPathVal_inj hp hodd hr1 hr2
        (congrArg (fun x : pmmgSpecialPathSet p n r ↦ x.1.1) hij); omega),
    fun v ↦ by
      obtain ⟨z, hz⟩ := exists_specialPathVal_eq hp hodd hr1 hr2 v
      have := (specialPathVal_le_iff hp z).mp
        (hz.symm ▸ ((mem_evenVertexSet_iff n v.1.1).mp v.1.2).2.2)
      refine ⟨⟨(z + (k₁ : ℤ)).toNat, by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
      dsimp [toPath]; rw [show (((z + (k₁ : ℤ)).toNat : ℤ) - (k₁ : ℤ)) = z by omega, hz]⟩
  let e : pmmgSpecialPathSet p n r ≃ Fin (k₁ + k₂) := (Equiv.ofBijective toPath hbij).symm
  refine ⟨e, fun {u v} ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hbij.2 u; obtain ⟨j, rfl⟩ := hbij.2 v
  have hi : e (toPath i) = i := e.apply_symm_apply i
  have hj : e (toPath j) = j := e.apply_symm_apply j
  rw [hi, hj, pathGraph_adj, comap_adj, Function.Embedding.coe_subtype,
    primeMultipleMissingGraph_adj_iff_mod4]
  dsimp [toPath]; rw [specialPathVal_adj_iff hp hodd hr1 hr2]; omega

/-- For any odd prime `p` and `1 ≤ r` with `2 * r < p`, the subgraph of `G(p, n)` induced by
`pmmgSpecialPathSet p n r` is isomorphic to a path graph. -/
theorem induce_pmmgSpecialPathSet_iso_pathGraph {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (n r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r < p) :
    Nonempty (((primeMultipleMissingGraph p n).induce (pmmgSpecialPathSet p n r)) ≃g
      pathGraph (pmmgSpecialPathSet p n r).ncard) := by
  have hiso := specialPathIsoFin (n := n) hp hodd hr1 hr2
  have hcard : specialPathK1 p r n + specialPathK2 p r n = (pmmgSpecialPathSet p n r).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr hiso.toEquiv, Nat.card_fin]
  refine ⟨hiso.trans ⟨finCongr hcard, fun {i j} ↦ ?_⟩⟩
  simp only [pathGraph_adj, Fin.val_cast, finCongr_apply]

private lemma add_mod_p_ne_zero_of_lt {p a b : ℕ} (hmod : (a + b) % p = 0)
    (ha0 : 0 < a) (hap : a < p) (hbp : b < p) (hab : a + b ≠ p) : False := by
  by_cases hlt : a + b < p
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · rw [show a + b = p + (a + b - p) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at hmod; omega

private lemma dvd_dist_iff_mod_eq {p a b : ℕ} (hdvd : p ∣ Nat.dist a b) : a % p = b % p := by
  rcases le_total a b with hle | hle <;>
    [rw [Nat.dist_eq_sub_of_le hle] at hdvd; rw [Nat.dist_eq_sub_of_le_right hle] at hdvd] <;>
    (obtain ⟨d, hd⟩ := hdvd;
      first | rw [show b = a + p * d by omega, Nat.add_mul_mod_self_left]
            | rw [show a = b + p * d by omega, Nat.add_mul_mod_self_left])

private lemma even_dist_of_even {a b : ℕ} (ha : Even a) (hb : Even b) : Even (Nat.dist a b) := by
  rcases le_total a b with hle | hle <;>
    [rw [Nat.dist_eq_sub_of_le hle]; rw [Nat.dist_eq_sub_of_le_right hle]] <;>
    [exact hb.tsub ha; exact ha.tsub hb]

/-- Every vertex of `pmmgIndepSet p n` is adjacent in `G(p, n)` to every vertex of
`pmmgSpecialPathSet p n r` (`1 ≤ r`, `2 * r < p`) belonging to the opposite partite set. -/
theorem adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet {p : ℕ} (hp : Nat.Prime p)
    (hodd : Odd p) {n r : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 * r < p)
    {u v : evenVertexSet n} (hu : u ∈ pmmgIndepSet p n) (hv : v ∈ pmmgSpecialPathSet p n r)
    (hopp : (u ∈ evenPartX n ∧ v ∈ evenPartY n) ∨ (u ∈ evenPartY n ∧ v ∈ evenPartX n)) :
    (primeMultipleMissingGraph p n).Adj u v := by
  rw [mem_pmmgIndepSet_iff] at hu; rw [mem_pmmgSpecialPathSet_iff] at hv
  rw [primeMultipleMissingGraph_adj_iff_mod4]
  have hm4 : (u.1 + v.1) % 4 = 2 := by
    rcases hopp with ⟨hux, hvy⟩ | ⟨huy, hvx⟩ <;>
      rw [mem_evenPartX_iff] at * <;> rw [mem_evenPartY_iff] at * <;> omega
  have hu_e := ((mem_evenVertexSet_iff n u.1).mp u.2).1
  have hv_e := ((mem_evenVertexSet_iff n v.1).mp v.2).1
  refine ⟨hm4, fun hnm ↦ ?_, fun hnm ↦ ?_⟩ <;>
    rw [isNonTrivialMultiple_iff_dvd_and_lt hp.pos] at hnm
  · have hmod := Nat.mod_eq_zero_of_dvd ((dvd_div_two_iff_of_even hodd (hu_e.add hv_e)).mp hnm.1)
    rw [Nat.add_mod, hu, zero_add, Nat.mod_mod] at hmod; omega
  · have := dvd_dist_iff_mod_eq
      ((dvd_div_two_iff_of_even hodd (even_dist_of_even hu_e hv_e)).mp hnm.1)
    omega

/-- For distinct `r₁ ≠ r₂` with `1 ≤ r₁, r₂` and `2 * r₁ < p`, `2 * r₂ < p`, every vertex of
`pmmgSpecialPathSet p n r₁` is adjacent in `G(p, n)` to every vertex of
`pmmgSpecialPathSet p n r₂` belonging to the opposite partite set. -/
theorem adj_of_mem_pmmgSpecialPathSet_of_ne {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    {n r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr1' : 2 * r₁ < p) (hr2 : 1 ≤ r₂) (hr2' : 2 * r₂ < p)
    (hne : r₁ ≠ r₂) {u v : evenVertexSet n}
    (hu : u ∈ pmmgSpecialPathSet p n r₁) (hv : v ∈ pmmgSpecialPathSet p n r₂)
    (hopp : (u ∈ evenPartX n ∧ v ∈ evenPartY n) ∨ (u ∈ evenPartY n ∧ v ∈ evenPartX n)) :
    (primeMultipleMissingGraph p n).Adj u v := by
  rw [mem_pmmgSpecialPathSet_iff] at hu hv; rw [primeMultipleMissingGraph_adj_iff_mod4]
  have hm4 : (u.1 + v.1) % 4 = 2 := by
    rcases hopp with ⟨hux, hvy⟩ | ⟨huy, hvx⟩ <;>
      rw [mem_evenPartX_iff] at * <;> rw [mem_evenPartY_iff] at * <;> omega
  have hu_e := ((mem_evenVertexSet_iff n u.1).mp u.2).1
  have hv_e := ((mem_evenVertexSet_iff n v.1).mp v.2).1
  refine ⟨hm4, fun hnm ↦ ?_, fun hnm ↦ ?_⟩ <;>
    rw [isNonTrivialMultiple_iff_dvd_and_lt hp.pos] at hnm
  · have hmod : (u.1 % p + v.1 % p) % p = 0 := by
      rw [← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd ((dvd_div_two_iff_of_even hodd (hu_e.add hv_e)).mp hnm.1)
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at hmod <;>
      exact add_mod_p_ne_zero_of_lt hmod (by omega) (by omega) (by omega) (by omega)
  · have := dvd_dist_iff_mod_eq
      ((dvd_div_two_iff_of_even hodd (even_dist_of_even hu_e hv_e)).mp hnm.1)
    omega

end GeneralOddPrimeStructure

section CompleteBipartiteEvenGraph

/-- The complete bipartite graph on `evenVertexSet n` with partite sets `evenPartX n` and
`evenPartY n`. -/
def completeBipartiteEvenGraph (n : ℕ) : SimpleGraph (evenVertexSet n) where
  Adj u v := (u ∈ evenPartX n ∧ v ∈ evenPartY n) ∨ (u ∈ evenPartY n ∧ v ∈ evenPartX n)
  symm.symm _ _ h := h.symm.imp And.symm And.symm
  loopless.irrefl u h := by
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;>
      exact Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n) hx hy

/-- Definitional expansion of `completeBipartiteEvenGraph`. -/
theorem completeBipartiteEvenGraph_def (n : ℕ) :
    completeBipartiteEvenGraph n =
      { Adj := fun u v ↦
          (u ∈ evenPartX n ∧ v ∈ evenPartY n) ∨ (u ∈ evenPartY n ∧ v ∈ evenPartX n)
        symm.symm := fun _ _ h ↦ h.symm.imp And.symm And.symm
        loopless.irrefl := fun u h ↦ by
          rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;>
            exact Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n) hx hy } := rfl

/-- Adjacency characterization of `completeBipartiteEvenGraph`. -/
@[simp, grind =]
theorem completeBipartiteEvenGraph_adj (n : ℕ) (u v : evenVertexSet n) :
    (completeBipartiteEvenGraph n).Adj u v ↔
      (u ∈ evenPartX n ∧ v ∈ evenPartY n) ∨ (u ∈ evenPartY n ∧ v ∈ evenPartX n) := Iff.rfl

/-- Decidable adjacency instance for `completeBipartiteEvenGraph`. -/
instance instDecidableRelCompleteBipartiteEvenGraph (n : ℕ) :
    DecidableRel (completeBipartiteEvenGraph n).Adj :=
  fun u v ↦ decidable_of_iff
    ((u.1 % 4 = 0 ∧ v.1 % 4 = 2) ∨ (u.1 % 4 = 2 ∧ v.1 % 4 = 0)) Iff.rfl

private lemma cross_part_iff_mod4 {n : ℕ} (u v : evenVertexSet n) :
    ((u ∈ evenPartX n ∧ v ∈ evenPartY n) ∨ (u ∈ evenPartY n ∧ v ∈ evenPartX n)) ↔
      (u.1 + v.1) % 4 = 2 := by
  have := Nat.even_iff.mp ((mem_evenVertexSet_iff n u.1).mp u.2).1
  have := Nat.even_iff.mp ((mem_evenVertexSet_iff n v.1).mp v.2).1
  rw [mem_evenPartX_iff, mem_evenPartY_iff, mem_evenPartY_iff, mem_evenPartX_iff]; omega

/-- Canonical graph isomorphism between `completeBipartiteEvenGraph n` and
`completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))`. -/
def completeBipartiteEvenGraphIsoFin (n : ℕ) :
    completeBipartiteEvenGraph n ≃g completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2)) :=
  let fwd : evenVertexSet n → Fin (n / 2) ⊕ Fin ((n + 1) / 2) := fun u ↦
    if hx : u.1 % 4 = 0 then .inl (evenPartXEquivFin n ⟨u, hx⟩)
    else .inr (evenPartYEquivFin n ⟨u, (Set.mem_union _ _ _ |>.mp
      ((evenPartX_union_evenPartY n).symm ▸ Set.mem_univ u)).resolve_left hx⟩)
  { toEquiv :=
      { toFun := fwd
        invFun := Sum.elim (fun i ↦ ((evenPartXEquivFin n).symm i).1)
          (fun j ↦ ((evenPartYEquivFin n).symm j).1)
        left_inv := fun u ↦ by
          dsimp only [fwd]
          by_cases hx : u.1 % 4 = 0 <;>
            simp only [hx, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
        right_inv := fun s ↦ by
          dsimp only [fwd]; rcases s with i | j
          · have hx : ((evenPartXEquivFin n).symm i).1.1 % 4 = 0 := ((evenPartXEquivFin n).symm i).2
            simp only [Sum.elim_inl, hx, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
          · have hy : ((evenPartYEquivFin n).symm j).1.1 % 4 = 2 := ((evenPartYEquivFin n).symm j).2
            have hnot : ¬ ((evenPartYEquivFin n).symm j).1.1 % 4 = 0 := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
    map_rel_iff' {u v} := by
      have := Nat.even_iff.mp ((mem_evenVertexSet_iff n u.1).mp u.2).1
      have := Nat.even_iff.mp ((mem_evenVertexSet_iff n v.1).mp v.2).1
      change (completeBipartiteGraph _ _).Adj (fwd u) (fwd v) ↔ _
      rw [completeBipartiteGraph_adj, completeBipartiteEvenGraph_adj, mem_evenPartX_iff,
        mem_evenPartY_iff, mem_evenPartY_iff, mem_evenPartX_iff]
      dsimp only [fwd]; split_ifs <;> simp <;> omega }

/-- `completeBipartiteEvenGraph n` is isomorphic to `K_{n / 2, (n + 1) / 2}`. -/
theorem nonempty_completeBipartiteEvenGraphIsoFin (n : ℕ) :
    Nonempty
      (completeBipartiteEvenGraph n ≃g completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))) :=
  ⟨completeBipartiteEvenGraphIsoFin n⟩

private lemma odd_sum_and_dist_of_mod4 {a b : ℕ} (ha : Even a) (hb : Even b)
    (hm4 : (a + b) % 4 = 2) : Odd ((a + b) / 2) ∧ Odd (Nat.dist a b / 2) := by
  have := Nat.even_iff.mp ha; have := Nat.even_iff.mp hb
  refine ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr ?_⟩
  rcases le_total a b with hle | hle <;>
    [rw [Nat.dist_eq_sub_of_le hle]; rw [Nat.dist_eq_sub_of_le_right hle]] <;> omega

private lemma not_isNonTrivialMultiple_of_odd_lt {p y : ℕ} (hy : Odd y)
    (hy_lt : y < 3 * p) : ¬ isNonTrivialMultiple p y := fun ⟨k, hk, heq⟩ ↦ by
  have hk_odd : Odd k := Nat.not_even_iff_odd.mp fun he ↦
    Nat.not_even_iff_odd.mpr hy (heq ▸ he.mul_left p)
  obtain ⟨m, rfl⟩ := hk_odd
  have : 3 * p ≤ p * (2 * m + 1) := by
    rw [Nat.mul_comm p]; exact Nat.mul_le_mul_right p (by omega)
  omega

private lemma adj_of_two_mul_le_three_mul {p n : ℕ} (hodd : Odd p) (hn : 2 * n ≤ 3 * p)
    {u v : evenVertexSet n} (hm4 : (u.1 + v.1) % 4 = 2) :
    (primeMultipleMissingGraph p n).Adj u v := by
  have hu := (mem_evenVertexSet_iff n u.1).mp u.2; have hv := (mem_evenVertexSet_iff n v.1).mp v.2
  obtain ⟨hs_odd, hd_odd⟩ := odd_sum_and_dist_of_mod4 hu.1 hv.1 hm4
  have hp_pos : 0 < p := by obtain ⟨t, rfl⟩ := hodd; omega
  have hne : u.1 ≠ v.1 := fun heq ↦ by have := Nat.even_iff.mp hv.1; rw [heq] at hm4; omega
  have hd_lt : Nat.dist u.1 v.1 / 2 < 3 * p := by
    rcases le_total u.1 v.1 with hle | hle <;>
      [rw [Nat.dist_eq_sub_of_le hle]; rw [Nat.dist_eq_sub_of_le_right hle]] <;> omega
  exact (primeMultipleMissingGraph_adj_iff_mod4 u v).mpr
    ⟨hm4, not_isNonTrivialMultiple_of_odd_lt hs_odd (by omega),
      not_isNonTrivialMultiple_of_odd_lt hd_odd hd_lt⟩

/-- When `2 * n ≤ 3 * p` for odd `p`, `G(p, n)` coincides with `completeBipartiteEvenGraph n`. -/
theorem primeMultipleMissingGraph_eq_completeBipartiteEvenGraph {p n : ℕ} (hodd : Odd p)
    (hn : 2 * n ≤ 3 * p) : primeMultipleMissingGraph p n = completeBipartiteEvenGraph n := by
  ext u v; rw [completeBipartiteEvenGraph_adj, cross_part_iff_mod4]
  exact ⟨fun h ↦ ((primeMultipleMissingGraph_adj_iff_mod4 u v).mp h).1,
    adj_of_two_mul_le_three_mul hodd hn⟩

private lemma edist_le_two_of_common {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huw : G.Adj u w) (hwv : G.Adj w v) : G.edist u v ≤ 2 :=
  (Walk.cons huw (Walk.cons hwv Walk.nil)).edist_le

/-- The extended diameter of `completeBipartiteEvenGraph n` is at most `2`. -/
theorem ediam_completeBipartiteEvenGraph_le_two (n : ℕ) :
    (completeBipartiteEvenGraph n).ediam ≤ 2 := by
  by_cases hn1 : n ≤ 1
  · have : Subsingleton (evenVertexSet n) := ⟨fun a b ↦ Subtype.ext (by
      have := (mem_evenVertexSet_iff n a.1).mp a.2
      have := (mem_evenVertexSet_iff n b.1).mp b.2; omega)⟩
    rw [ediam_eq_zero_of_subsingleton]; exact bot_le
  · let v2 : evenVertexSet n := ⟨2, ⟨by decide, by decide, by omega⟩⟩
    let v4 : evenVertexSet n := ⟨4, ⟨by decide, by decide, by omega⟩⟩
    have hv2 : v2 ∈ evenPartY n := (mem_evenPartY_iff n v2).mpr (by dsimp [v2])
    have hv4 : v4 ∈ evenPartX n := (mem_evenPartX_iff n v4).mpr (by dsimp [v4])
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hcov : ∀ w : evenVertexSet n, w ∈ evenPartX n ∨ w ∈ evenPartY n := fun w ↦
      Set.mem_union _ _ _ |>.mp ((evenPartX_union_evenPartY n).symm ▸ Set.mem_univ w)
    rcases hcov u with hu | hu <;> rcases hcov v with hv | hv
    · exact edist_le_two_of_common (.inl ⟨hu, hv2⟩) (.inr ⟨hv2, hv⟩)
    · exact ((completeBipartiteEvenGraph n).edist_le (Adj.toWalk (.inl ⟨hu, hv⟩))).trans
        (by decide : (1 : ℕ∞) ≤ 2)
    · exact ((completeBipartiteEvenGraph n).edist_le (Adj.toWalk (.inr ⟨hu, hv⟩))).trans
        (by decide : (1 : ℕ∞) ≤ 2)
    · exact edist_le_two_of_common (.inr ⟨hu, hv4⟩) (.inl ⟨hv4, hv⟩)

end CompleteBipartiteEvenGraph

end Papers.arxiv_2501_02529
