module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Alejandro Leyva, "Chromatic
   numbers of rank-two Abelian Cayley graphs", arXiv:2511.03028v1,
   https://arxiv.org/abs/2511.03028v1, DOI: https://doi.org/10.1007/s00373-026-03080-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03028.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Machinery for Heuberger's Circulant Classification (`arXiv:2511.03028`)

Provides basic adjacency and coloring criteria for Heuberger circulants `C_n(a, b)`,
the product 3-coloring when both `gcd(a, n) ≥ 2` and `gcd(b, n) ≥ 2`, the circular
3-coloring lemma, and the discrete 2-runner lemma, proved completely under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.03028».heubergerCirculant_adj_iff`
- `Papers.«arxiv-2511.03028».heubergerCirculant_colorable_iff`
- `Papers.«arxiv-2511.03028».colorable_iff_of_unit_mul`
- `Papers.«arxiv-2511.03028».heubergerCirculant_colorable_three_of_both_gcd_ge_two`
- `Papers.«arxiv-2511.03028».cn_1_s_colorable_three_of_runner`
- `Papers.«arxiv-2511.03028».exists_two_runner`

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: auxiliary 3-coloring machinery supporting Theorem 2.3 (Heuberger
  2003, Theorem 3) in Section 2.2.
-/

namespace Papers.arxiv_2511_03028

public section

/-! ### Basic properties and coloring criteria for Heuberger circulants -/

/-- Any admissible Heuberger circulant has `|n| ≥ 2`. -/
lemma two_le_natAbs_of_params {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b) : 2 ≤ n.natAbs := by
  rw [isHeubergerCirculantParams_iff] at h
  rcases h with ⟨_, hn0, hna, _⟩
  by_contra hlt
  have h1 : n.natAbs = 1 := by omega
  have hdvd : n ∣ a := by
    rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl <;> simp
  exact hna hdvd

/-- If `n ∤ x`, then `(x : ZMod n.natAbs) ≠ 0`. -/
lemma intCast_ne_zero_of_not_dvd {n x : ℤ} (h : ¬ (n ∣ x)) :
    (x : ZMod n.natAbs) ≠ 0 := by
  intro hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd] at hz
  exact h hz

/-- Adjacency characterization in an admissible Heuberger circulant `C_n(a, b)`. -/
lemma heubergerCirculant_adj_iff {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b) (u v : ZMod n.natAbs) :
    (heubergerCirculant n a b).Adj u v ↔
      v - u = (a : ZMod n.natAbs) ∨ v - u = -(a : ZMod n.natAbs) ∨
      v - u = (b : ZMod n.natAbs) ∨ v - u = -(b : ZMod n.natAbs) := by
  rw [isHeubergerCirculantParams_iff] at h
  have ha : (a : ZMod n.natAbs) ≠ 0 := intCast_ne_zero_of_not_dvd h.2.2.1
  have hb : (b : ZMod n.natAbs) ≠ 0 := intCast_ne_zero_of_not_dvd h.2.2.2
  rw [heubergerCirculant_def]
  simp only [SimpleGraph.circulantGraph, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, (h1 | h1) | (h1 | h1)⟩
    · exact Or.inr (Or.inl (by rw [← neg_sub, h1]))
    · exact Or.inr (Or.inr (Or.inr (by rw [← neg_sub, h1])))
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h1))
  · rintro (h1 | h1 | h1 | h1)
    · refine ⟨fun heq => ha (by rw [← h1, heq, sub_self]), Or.inr (Or.inl h1)⟩
    · refine ⟨fun heq => ha (by rw [← neg_eq_zero, ← h1, heq, sub_self]),
        Or.inl (Or.inl (by rw [← neg_sub, h1, neg_neg]))⟩
    · refine ⟨fun heq => hb (by rw [← h1, heq, sub_self]), Or.inr (Or.inr h1)⟩
    · refine ⟨fun heq => hb (by rw [← neg_eq_zero, ← h1, heq, sub_self]),
        Or.inl (Or.inr (by rw [← neg_sub, h1, neg_neg]))⟩

/-- Explicit `k`-colorability characterization for an admissible Heuberger circulant `C_n(a, b)`. -/
lemma heubergerCirculant_colorable_iff {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b) (k : ℕ) :
    (heubergerCirculant n a b).Colorable k ↔
      ∃ c : ZMod n.natAbs → Fin k, ∀ x : ZMod n.natAbs,
        c (x + (a : ZMod n.natAbs)) ≠ c x ∧ c (x + (b : ZMod n.natAbs)) ≠ c x := by
  constructor
  · rintro ⟨C⟩
    refine ⟨C, fun x => ⟨?_, ?_⟩⟩
    · exact (C.valid ((heubergerCirculant_adj_iff h x (x + a)).mpr
        (Or.inl (by ring)))).symm
    · exact (C.valid ((heubergerCirculant_adj_iff h x (x + b)).mpr
        (Or.inr (Or.inr (Or.inl (by ring)))))).symm
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} hadj => ?_⟩
    rcases (heubergerCirculant_adj_iff h u v).mp hadj with h1 | h1 | h1 | h1
    · have hv : v = u + a := eq_add_of_sub_eq' h1
      rw [hv]; exact (hc u).1.symm
    · have hu : u = v + a := by
        rw [← neg_eq_iff_eq_neg, neg_sub] at h1
        exact eq_add_of_sub_eq' h1
      rw [hu]; exact (hc v).1
    · have hv : v = u + b := eq_add_of_sub_eq' h1
      rw [hv]; exact (hc u).2.symm
    · have hu : u = v + b := by
        rw [← neg_eq_iff_eq_neg, neg_sub] at h1
        exact eq_add_of_sub_eq' h1
      rw [hu]; exact (hc v).2

/-- Symmetry of `heubergerCirculant n a b` in `a` and `b`. -/
lemma heubergerCirculant_comm (n a b : ℤ) :
    heubergerCirculant n a b = heubergerCirculant n b a := by
  rw [heubergerCirculant_def, heubergerCirculant_def, Set.pair_comm]

/-- Symmetry of `IsHeubergerCirculantParams n a b` in `a` and `b`. -/
lemma isHeubergerCirculantParams_comm {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b) : IsHeubergerCirculantParams n b a := by
  rw [isHeubergerCirculantParams_iff] at h ⊢
  exact ⟨by rw [Int.gcd_comm b a]; exact h.1, h.2.1, h.2.2.2, h.2.2.1⟩

/-- If `G` is `k`-colorable (`k ≥ 1`) and not `(k - 1)`-colorable, then `χ(G) = k`. -/
lemma chromaticNumber_eq_of_colorable_not_colorable {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (h1 : G.Colorable k) (h2 : ¬ G.Colorable (k - 1)) :
    G.chromaticNumber = k := by
  apply le_antisymm
  · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr h1
  · rw [SimpleGraph.chromaticNumber_eq_biInf]
    refine le_iInf₂ fun m hm => ?_
    by_contra hlt
    have hmle : m ≤ k - 1 := by
      have : m < k := by exact_mod_cast (lt_of_not_ge hlt)
      omega
    exact h2 (hm.mono hmle)

/-- No admissible Heuberger circulant is 1-colorable. -/
lemma not_colorable_one_of_params {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b) : ¬ (heubergerCirculant n a b).Colorable 1 := by
  rw [heubergerCirculant_colorable_iff h 1]
  rintro ⟨c, hc⟩
  exact (hc 0).1 (Subsingleton.elim _ _)

/-- If `Int.gcd a n = 1`, then `(a : ZMod n.natAbs)` is a unit. -/
lemma isUnit_intCast_of_gcd_eq_one {a n : ℤ} (h : Int.gcd a n = 1) :
    IsUnit (a : ZMod n.natAbs) := by
  have hcop : Nat.Coprime a.natAbs n.natAbs := h
  have hu : IsUnit (a.natAbs : ZMod n.natAbs) :=
    (ZMod.isUnit_iff_coprime a.natAbs n.natAbs).mpr hcop
  rcases Int.natAbs_eq a with ha | ha
  · have ha' : (a : ZMod n.natAbs) = (a.natAbs : ZMod n.natAbs) := by
      conv_lhs => rw [ha]
      simp
    rw [ha']
    exact hu
  · have hneg : (a : ZMod n.natAbs) = -(a.natAbs : ZMod n.natAbs) := by
      have : a = -(a.natAbs : ℤ) := by omega
      rw [this]; simp
    rw [hneg]
    exact hu.neg

/-- Scaling generators by a unit (up to sign) preserves `k`-colorability of a circulant. -/
lemma colorable_iff_of_unit_mul {N : ℕ} {a b a' b' : ZMod N}
    (u : (ZMod N)ˣ)
    (ha : (u : ZMod N) * a = a' ∨ (u : ZMod N) * a = -a')
    (hb : (u : ZMod N) * b = b' ∨ (u : ZMod N) * b = -b') (k : ℕ) :
    (∃ c : ZMod N → Fin k, ∀ x, c (x + a) ≠ c x ∧ c (x + b) ≠ c x) ↔
    (∃ c : ZMod N → Fin k, ∀ x, c (x + a') ≠ c x ∧ c (x + b') ≠ c x) := by
  have step : ∀ {y : ZMod N} {c : ZMod N → Fin k},
      (∀ z, c (z + y) ≠ c z) → ∀ z, c (z + (-y)) ≠ c z := by
    intro y c hc z
    have h1 := hc (z + (-y))
    simpa [add_assoc] using h1.symm
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => c ((u⁻¹ : ZMod N) * x), fun x => ⟨?_, ?_⟩⟩
    · dsimp only
      rcases ha with ha | ha
      · have hmul : (u⁻¹ : ZMod N) * (x + a') = (u⁻¹ : ZMod N) * x + a := by
          rw [mul_add, ← ha, ← mul_assoc]; simp
        rw [hmul]; exact (hc _).1
      · have hmul : (u⁻¹ : ZMod N) * (x + a') = (u⁻¹ : ZMod N) * x + (-a) := by
          have : (u⁻¹ : ZMod N) * a' = -a := by
            calc (u⁻¹ : ZMod N) * a' = (u⁻¹ : ZMod N) * -((u : ZMod N) * a) := by
                  rw [ha, neg_neg]
              _ = -((u⁻¹ : ZMod N) * (u : ZMod N) * a) := by ring
              _ = -a := by simp
          rw [mul_add, this]
        rw [hmul]; exact step (fun z => (hc z).1) _
    · dsimp only
      rcases hb with hb | hb
      · have hmul : (u⁻¹ : ZMod N) * (x + b') = (u⁻¹ : ZMod N) * x + b := by
          rw [mul_add, ← hb, ← mul_assoc]; simp
        rw [hmul]; exact (hc _).2
      · have hmul : (u⁻¹ : ZMod N) * (x + b') = (u⁻¹ : ZMod N) * x + (-b) := by
          have : (u⁻¹ : ZMod N) * b' = -b := by
            calc (u⁻¹ : ZMod N) * b' = (u⁻¹ : ZMod N) * -((u : ZMod N) * b) := by
                  rw [hb, neg_neg]
              _ = -((u⁻¹ : ZMod N) * (u : ZMod N) * b) := by ring
              _ = -b := by simp
          rw [mul_add, this]
        rw [hmul]; exact step (fun z => (hc z).2) _
  · rintro ⟨c, hc⟩
    refine ⟨fun x => c ((u : ZMod N) * x), fun x => ⟨?_, ?_⟩⟩
    · dsimp only
      rcases ha with ha | ha
      · rw [mul_add, ha]; exact (hc _).1
      · rw [mul_add, ha]; exact step (fun z => (hc z).1) _
    · dsimp only
      rcases hb with hb | hb
      · rw [mul_add, hb]; exact (hc _).2
      · rw [mul_add, hb]; exact step (fun z => (hc z).2) _

/-! ### Cycle 3-coloring and CRT product coloring -/

/-- A standard 3-coloring of the cycle `C_m` for any `m ≥ 2`. -/
private def cycleThreeColor (m : ℕ) (x : ZMod m) : ZMod 3 :=
  if x.val + 1 = m ∧ Odd m then 2 else ((x.val % 2 : ℕ) : ZMod 3)

private lemma cycleThreeColor_add_one_ne {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) :
    cycleThreeColor m (x + 1) ≠ cycleThreeColor m x := by
  have : NeZero m := ⟨by omega⟩
  have hlt : x.val < m := ZMod.val_lt x
  have hval1 : (x + 1).val = if x.val + 1 < m then x.val + 1 else 0 := by
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
    split_ifs with h1
    · exact Nat.mod_eq_of_lt h1
    · have : x.val + 1 = m := by omega
      rw [this, Nat.mod_self]
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  simp only [cycleThreeColor]
  rw [hval1]
  by_cases h1 : x.val + 1 < m
  · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)]
    have hnot : ¬ (x.val + 1 = m ∧ Odd m) := fun h => by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    split_ifs with h2
    · rcases Nat.mod_two_eq_zero_or_one x.val with hmod | hmod
      · rw [hmod]; exact h02.symm
      · rw [hmod]; exact h12.symm
    · rcases Nat.mod_two_eq_zero_or_one x.val with hmod | hmod
      · have hmod' : (x.val + 1) % 2 = 1 := by omega
        rw [hmod, hmod']; exact h01.symm
      · have hmod' : (x.val + 1) % 2 = 0 := by omega
        rw [hmod, hmod']; exact h01
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
    have hxm : x.val + 1 = m := by omega
    have hnot0 : ¬ (0 + 1 = m ∧ Odd m) := fun h => by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot0)]
    by_cases hodd : Odd m
    · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hxm, hodd⟩ h)]
      exact h02
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hodd)]
      have hev : Even m := Nat.not_odd_iff_even.mp hodd
      have hmod : x.val % 2 = 1 := by
        rcases hev with ⟨k, hk⟩
        omega
      rw [hmod]; exact h01

/-- Every cycle `C_N(1, 1)` with `N ≥ 2` admits a proper 3-coloring. -/
lemma cn_1_1_colorable_three {N : ℕ} (hN : 2 ≤ N) :
    ∃ c : ZMod N → Fin 3, ∀ z : ZMod N, c (z + 1) ≠ c z ∧ c (z + 1) ≠ c z := by
  refine ⟨fun z => ⟨(cycleThreeColor N z).val, ZMod.val_lt _⟩, fun z => ?_⟩
  have hne : (⟨(cycleThreeColor N (z + 1)).val, ZMod.val_lt _⟩ : Fin 3) ≠
      ⟨(cycleThreeColor N z).val, ZMod.val_lt _⟩ := fun heq =>
    cycleThreeColor_add_one_ne hN z (ZMod.val_injective 3 (congrArg Fin.val heq))
  exact ⟨hne, hne⟩

/-- Subcase 5a: if both `gcd(a, n) ≥ 2` and `gcd(b, n) ≥ 2`, then `C_n(a, b)` is 3-colorable
via the product of cycle 3-colorings modulo `gcd(b, n)` and `gcd(a, n)`. -/
lemma heubergerCirculant_colorable_three_of_both_gcd_ge_two {n a b : ℤ}
    (h : IsHeubergerCirculantParams n a b)
    (hd1 : 2 ≤ Int.gcd a n) (hd2 : 2 ≤ Int.gcd b n) :
    (heubergerCirculant n a b).Colorable 3 := by
  rw [heubergerCirculant_colorable_iff h 3]
  set N := n.natAbs
  set d₁ := Int.gcd a n
  set d₂ := Int.gcd b n
  have h1N : d₁ ∣ N := Int.ofNat_dvd_left.mp (Int.gcd_dvd_right (a := a) (b := n))
  have h2N : d₂ ∣ N := Int.ofNat_dvd_left.mp (Int.gcd_dvd_right (a := b) (b := n))
  have hgcd := ((isHeubergerCirculantParams_iff n a b).mp h).1
  have ha_d2 : Int.gcd a (d₂ : ℤ) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    apply Nat.dvd_gcd
    · apply Nat.dvd_gcd
      · exact Int.ofNat_dvd_left.mp (Int.gcd_dvd_left (a := a) (b := (d₂ : ℤ)))
      · have hgd2 : Int.gcd a (d₂ : ℤ) ∣ d₂ := by
          simpa using Int.ofNat_dvd_left.mp (Int.gcd_dvd_right (a := a) (b := (d₂ : ℤ)))
        exact dvd_trans hgd2 (Int.ofNat_dvd_left.mp (Int.gcd_dvd_left (a := b) (b := n)))
    · have hgd2 : Int.gcd a (d₂ : ℤ) ∣ d₂ := by
        simpa using Int.ofNat_dvd_left.mp (Int.gcd_dvd_right (a := a) (b := (d₂ : ℤ)))
      exact dvd_trans hgd2 h2N
  have hb_d1 : Int.gcd b (d₁ : ℤ) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    apply Nat.dvd_gcd
    · apply Nat.dvd_gcd
      · have hgd1 : Int.gcd b (d₁ : ℤ) ∣ d₁ := by
          simpa using Int.ofNat_dvd_left.mp (Int.gcd_dvd_right (a := b) (b := (d₁ : ℤ)))
        exact dvd_trans hgd1 (Int.ofNat_dvd_left.mp (Int.gcd_dvd_left (a := a) (b := n)))
      · exact Int.ofNat_dvd_left.mp (Int.gcd_dvd_left (a := b) (b := (d₁ : ℤ)))
    · have hgd1 : Int.gcd b (d₁ : ℤ) ∣ d₁ := by
        simpa using Int.ofNat_dvd_left.mp (Int.gcd_dvd_right (a := b) (b := (d₁ : ℤ)))
      exact dvd_trans hgd1 h1N
  have hau : IsUnit (a : ZMod d₂) := by
    simpa using isUnit_intCast_of_gcd_eq_one ha_d2
  have hbu : IsUnit (b : ZMod d₁) := by
    simpa using isUnit_intCast_of_gcd_eq_one hb_d1
  rcases hau with ⟨ua, hua⟩
  rcases hbu with ⟨ub, hub⟩
  let φ₁ : ZMod N →+* ZMod d₁ := ZMod.castHom h1N (ZMod d₁)
  let φ₂ : ZMod N →+* ZMod d₂ := ZMod.castHom h2N (ZMod d₂)
  let f : ZMod N → ZMod 3 := fun x =>
    cycleThreeColor d₂ ((ua⁻¹ : ZMod d₂) * φ₂ x) +
    cycleThreeColor d₁ ((ub⁻¹ : ZMod d₁) * φ₁ x)
  have hφ₁a : φ₁ (a : ZMod N) = 0 := by
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.gcd_dvd_left (a := a) (b := n)
  have hφ₂b : φ₂ (b : ZMod N) = 0 := by
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.gcd_dvd_left (a := b) (b := n)
  refine ⟨fun x => ⟨(f x).val, ZMod.val_lt _⟩, fun x => ⟨?_, ?_⟩⟩
  · intro heq
    have hf : f (x + (a : ZMod N)) = f x := ZMod.val_injective 3 (congrArg Fin.val heq)
    simp only [f, map_add, hφ₁a, add_zero, map_intCast] at hf
    have hmul : (ua⁻¹ : ZMod d₂) * (φ₂ x + (a : ZMod d₂)) = (ua⁻¹ : ZMod d₂) * φ₂ x + 1 := by
      rw [mul_add, ← hua]; simp
    rw [hmul] at hf
    exact cycleThreeColor_add_one_ne hd2 _ (add_right_cancel hf)
  · intro heq
    have hf : f (x + (b : ZMod N)) = f x := ZMod.val_injective 3 (congrArg Fin.val heq)
    simp only [f, map_add, hφ₂b, add_zero, map_intCast] at hf
    have hmul : (ub⁻¹ : ZMod d₁) * (φ₁ x + (b : ZMod d₁)) = (ub⁻¹ : ZMod d₁) * φ₁ x + 1 := by
      rw [mul_add, ← hub]; simp
    rw [hmul] at hf
    exact cycleThreeColor_add_one_ne hd1 _ (add_left_cancel hf)

/-! ### Circular 3-coloring and discrete 2-runner lemmas -/

/-- Circular 3-coloring lemma: if `k % N` and `(k * s) % N` both lie in `[N/3, 2N/3]`,
then `x ↦ ⌊3 * ((k * x) % N) / N⌋` is a proper 3-coloring of `C_N(1, s)`. -/
lemma cn_1_s_colorable_three_of_runner {N s k : ℕ} (hN : 1 ≤ N)
    (hk1 : N ≤ 3 * (k % N) ∧ 3 * (k % N) ≤ 2 * N)
    (hks : N ≤ 3 * ((k * s) % N) ∧ 3 * ((k * s) % N) ≤ 2 * N) :
    ∃ c : ZMod N → Fin 3, ∀ x : ZMod N, c (x + 1) ≠ c x ∧ c (x + (s : ZMod N)) ≠ c x := by
  have : NeZero N := ⟨by omega⟩
  have hN2 : 2 ≤ N := by
    have hklt : k % N < N := Nat.mod_lt _ (by omega)
    omega
  have hstep : ∀ (r δ : ℕ), r < N → N ≤ 3 * δ → 3 * δ ≤ 2 * N →
      (3 * ((r + δ) % N)) / N ≠ (3 * r) / N := by
    intro r δ hr hδ1 hδ2
    by_cases hlt : r + δ < N
    · rw [Nat.mod_eq_of_lt hlt]
      have hge : 3 * r + N ≤ 3 * (r + δ) := by omega
      have hdiv : (3 * r) / N + 1 ≤ (3 * (r + δ)) / N := by
        calc (3 * r) / N + 1 = (3 * r + N) / N := by
              rw [Nat.add_div_right _ (by omega)]
          _ ≤ (3 * (r + δ)) / N := Nat.div_le_div_right hge
      omega
    · have hsub : (r + δ) % N = r + δ - N := by
        have h1 : r + δ = (r + δ - N) + N := by omega
        have hlt' : r + δ - N < N := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
      rw [hsub]
      have hle : 3 * (r + δ - N) + N ≤ 3 * r := by omega
      have hdiv : (3 * (r + δ - N)) / N + 1 ≤ (3 * r) / N := by
        calc (3 * (r + δ - N)) / N + 1 = (3 * (r + δ - N) + N) / N := by
              rw [Nat.add_div_right _ (by omega)]
          _ ≤ (3 * r) / N := Nat.div_le_div_right hle
      omega
  let c : ZMod N → Fin 3 := fun x =>
    ⟨(3 * ((k * x.val) % N)) / N, by
      have h1 : (k * x.val) % N < N := Nat.mod_lt _ (by omega)
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
  refine ⟨c, fun x => ⟨?_, ?_⟩⟩
  · intro heq
    have hfin : (3 * ((k * (x + 1).val) % N)) / N = (3 * ((k * x.val) % N)) / N :=
      congrArg Fin.val heq
    have hmod : (k * (x + 1).val) % N = ((k * x.val) % N + k % N) % N := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega)]
      calc (k * ((x.val + 1) % N)) % N
          = (k * (x.val + 1)) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (k * x.val + k) % N := by rw [Nat.mul_add, mul_one]
        _ = ((k * x.val) % N + k % N) % N := Nat.add_mod _ _ _
    rw [hmod] at hfin
    exact hstep _ _ (Nat.mod_lt _ (by omega)) hk1.1 hk1.2 hfin
  · intro heq
    have hfin : (3 * ((k * (x + (s : ZMod N)).val) % N)) / N = (3 * ((k * x.val) % N)) / N :=
      congrArg Fin.val heq
    have hmod : (k * (x + (s : ZMod N)).val) % N = ((k * x.val) % N + (k * s) % N) % N := by
      rw [ZMod.val_add, ZMod.val_natCast]
      calc (k * ((x.val + s % N) % N)) % N
          = (k * (x.val + s % N)) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (k * x.val + k * (s % N)) % N := by rw [Nat.mul_add]
        _ = ((k * x.val) % N + (k * (s % N)) % N) % N := Nat.add_mod _ _ _
        _ = ((k * x.val) % N + (k * s) % N) % N := by
            congr 2; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod] at hfin
    exact hstep _ _ (Nat.mod_lt _ (by omega)) hks.1 hks.2 hfin

/-- Forward discrete intermediate value lemma modulo `N`: if `step ≤ R - L + 1` and
the forward distance from `x₀ % N` to `[L, R]` is at most `steps * step`, then some
`t ≤ steps` hits `[L, R]`. -/
private lemma exists_hit_interval_fwd {N L R step : ℕ}
    (hN : 0 < N) (hLR : L ≤ R) (hRN : R < N) (hstep : step ≤ R - L + 1) :
    ∀ (steps x₀ : ℕ),
      (L ≤ x₀ % N ∧ x₀ % N ≤ R) ∨ (L + N - x₀ % N) % N ≤ steps * step →
      ∃ t ≤ steps, L ≤ (x₀ + t * step) % N ∧ (x₀ + t * step) % N ≤ R := by
  intro steps
  induction steps with
  | zero =>
    intro x₀ h
    refine ⟨0, le_refl 0, ?_⟩
    simp only [zero_mul, add_zero]
    rcases h with h | h
    · exact h
    · have hx : x₀ % N < N := Nat.mod_lt _ hN
      have h0 : (L + N - x₀ % N) % N = 0 := by omega
      have hL : x₀ % N = L := by
        by_cases hlt : x₀ % N < L
        · have : L + N - x₀ % N = (L - x₀ % N) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
          omega
        · by_cases heq : x₀ % N = L
          · exact heq
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      omega
  | succ steps ih =>
    intro x₀ h
    by_cases hhit : L ≤ x₀ % N ∧ x₀ % N ≤ R
    · exact ⟨0, Nat.zero_le _, by simpa using hhit⟩
    · rcases h with h | hdist
      · exact absurd h hhit
      · have hx : x₀ % N < N := Nat.mod_lt _ hN
        have hstepN : step < N := by omega
        set d := (L + N - x₀ % N) % N
        have hd_pos : 0 < d := by
          by_contra h0
          have hd0 : (L + N - x₀ % N) % N = 0 := by omega
          by_cases hlt : x₀ % N < L
          · have : L + N - x₀ % N = (L - x₀ % N) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0; omega
          · by_cases heq : x₀ % N = L
            · exact hhit ⟨by omega, by omega⟩
            · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
        have hd_eq : (x₀ % N + d) % N = L := by
          by_cases hlt : x₀ % N < L
          · have hdv : d = L - x₀ % N := by
              have : L + N - x₀ % N = (L - x₀ % N) + N := by omega
              rw [show d = (L + N - x₀ % N) % N from rfl, this, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hdv, show x₀ % N + (L - x₀ % N) = L by omega, Nat.mod_eq_of_lt (by omega)]
          · have hgt : R < x₀ % N := by omega
            have hdv : d = L + N - x₀ % N := Nat.mod_eq_of_lt (by omega)
            rw [hdv, show x₀ % N + (L + N - x₀ % N) = L + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        by_cases hge : d ≤ step
        · refine ⟨1, by omega, ?_⟩
          have hmod : (x₀ + 1 * step) % N = L + (step - d) := by
            calc (x₀ + 1 * step) % N
                = (x₀ % N + step) % N := by rw [one_mul, ← Nat.mod_add_mod]
              _ = ((x₀ % N + d) + (step - d)) % N := by congr 1; omega
              _ = ((x₀ % N + d) % N + (step - d)) % N := by rw [Nat.mod_add_mod]
              _ = (L + (step - d)) % N := by rw [hd_eq]
              _ = L + (step - d) := Nat.mod_eq_of_lt (by omega)
          rw [hmod]; omega
        · have hnext_dist : (L + N - (x₀ + step) % N) % N = d - step := by
            by_cases hlt : x₀ % N < L
            · have hdv : d = L - x₀ % N := by
                have : L + N - x₀ % N = (L - x₀ % N) + N := by omega
                rw [show d = (L + N - x₀ % N) % N from rfl, this, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              have hxm : (x₀ + step) % N = x₀ % N + step := by
                rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
              rw [hxm]
              have : L + N - (x₀ % N + step) = (d - step) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hgt : R < x₀ % N := by omega
              have hdv : d = L + N - x₀ % N := Nat.mod_eq_of_lt (by omega)
              by_cases hwrap : x₀ % N + step < N
              · have hxm : (x₀ + step) % N = x₀ % N + step := by
                  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hwrap]
                rw [hxm, Nat.mod_eq_of_lt (by omega)]; omega
              · have hxm : (x₀ + step) % N = x₀ % N + step - N := by
                  calc (x₀ + step) % N
                      = (x₀ % N + step) % N := by rw [← Nat.mod_add_mod]
                    _ = ((x₀ % N + step - N) + N) % N := by congr 1; omega
                    _ = x₀ % N + step - N := by
                          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hxm]
                have : L + N - (x₀ % N + step - N) = (d - step) + N := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hih := ih (x₀ + step) (Or.inr (by
            rw [hnext_dist]
            have : (steps + 1) * step = steps * step + step := by ring
            omega))
          rcases hih with ⟨t, ht, hlo, hhi⟩
          refine ⟨t + 1, by omega, ?_⟩
          have heq : x₀ + (t + 1) * step = x₀ + step + t * step := by ring
          rw [heq]; exact ⟨hlo, hhi⟩

/-- Backward discrete intermediate value lemma modulo `N`: stepping by `N - d` (i.e. `-d mod N`)
from `x₀` hits `[L, R]` within `steps` steps if `distBack(x₀) ≤ steps * d`. -/
private lemma exists_hit_interval_bwd {N L R d : ℕ}
    (hN : 0 < N) (hLR : L ≤ R) (hRN : R < N) (hd : d ≤ R - L + 1) :
    ∀ (steps x₀ : ℕ),
      (L ≤ x₀ % N ∧ x₀ % N ≤ R) ∨ (x₀ % N + N - R) % N ≤ steps * d →
      ∃ t ≤ steps, L ≤ (x₀ + t * (N - d)) % N ∧ (x₀ + t * (N - d)) % N ≤ R := by
  intro steps
  induction steps with
  | zero =>
    intro x₀ h
    refine ⟨0, le_refl 0, ?_⟩
    simp only [zero_mul, add_zero]
    rcases h with h | h
    · exact h
    · have hx : x₀ % N < N := Nat.mod_lt _ hN
      have h0 : (x₀ % N + N - R) % N = 0 := by omega
      have hR : x₀ % N = R := by
        by_cases hgt : R < x₀ % N
        · have : x₀ % N + N - R = (x₀ % N - R) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · by_cases heq : x₀ % N = R
          · exact heq
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      omega
  | succ steps ih =>
    intro x₀ h
    by_cases hhit : L ≤ x₀ % N ∧ x₀ % N ≤ R
    · exact ⟨0, Nat.zero_le _, by simpa using hhit⟩
    · rcases h with h | hdist
      · exact absurd h hhit
      · have hx : x₀ % N < N := Nat.mod_lt _ hN
        set b := (x₀ % N + N - R) % N
        have hb_pos : 0 < b := by
          by_contra h0
          have hb0 : (x₀ % N + N - R) % N = 0 := by omega
          by_cases hgt : R < x₀ % N
          · have : x₀ % N + N - R = (x₀ % N - R) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hb0; omega
          · by_cases heq : x₀ % N = R
            · exact hhit ⟨by omega, by omega⟩
            · rw [Nat.mod_eq_of_lt (by omega)] at hb0; omega
        have hstep_mod : ∀ y : ℕ, (y + (N - d)) % N =
            if d ≤ y % N then y % N - d else y % N + N - d := by
          intro y
          have hy : y % N < N := Nat.mod_lt _ hN
          have hdN : d ≤ N := by omega
          split_ifs with hle
          · have h1 : y % N + (N - d) = (y % N - d) + N := by omega
            calc (y + (N - d)) % N
                = (y % N + (N - d)) % N := by rw [← Nat.mod_add_mod]
              _ = ((y % N - d) + N) % N := by rw [h1]
              _ = y % N - d := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · calc (y + (N - d)) % N
                = (y % N + (N - d)) % N := by rw [← Nat.mod_add_mod]
              _ = y % N + N - d := by
                  rw [show y % N + (N - d) = y % N + N - d by omega, Nat.mod_eq_of_lt (by omega)]
        by_cases hge : b ≤ d
        · refine ⟨1, by omega, ?_⟩
          rw [one_mul, hstep_mod x₀]
          by_cases hgt : R < x₀ % N
          · have hbv : b = x₀ % N - R := by
              have : x₀ % N + N - R = (x₀ % N - R) + N := by omega
              rw [show b = (x₀ % N + N - R) % N from rfl, this, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            split_ifs <;> omega
          · have hlt : x₀ % N < L := by omega
            have hbv : b = x₀ % N + N - R := Nat.mod_eq_of_lt (by omega)
            split_ifs <;> omega
        · have hnext_dist : ((x₀ + (N - d)) % N + N - R) % N = b - d := by
            rw [hstep_mod x₀]
            by_cases hgt : R < x₀ % N
            · have hbv : b = x₀ % N - R := by
                have : x₀ % N + N - R = (x₀ % N - R) + N := by omega
                rw [show b = (x₀ % N + N - R) % N from rfl, this, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [ite_eq_left_iff.mpr (by omega)]
              have : x₀ % N - d + N - R = (b - d) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hlt : x₀ % N < L := by omega
              have hbv : b = x₀ % N + N - R := Nat.mod_eq_of_lt (by omega)
              split_ifs with hle
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
              · have : x₀ % N + N - d + N - R = (b - d) + N := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hih := ih (x₀ + (N - d)) (Or.inr (by
            rw [hnext_dist]
            have : (steps + 1) * d = steps * d + d := by ring
            omega))
          rcases hih with ⟨t, ht, hlo, hhi⟩
          refine ⟨t + 1, by omega, ?_⟩
          have heq : x₀ + (t + 1) * (N - d) = x₀ + (N - d) + t * (N - d) := by ring
          rw [heq]; exact ⟨hlo, hhi⟩

/-- Small cases (`3 ≤ N < 33`) of the discrete 2-runner lemma, verified by finite decision. -/
private def checkSmallTwoRunner (N s : ℕ) : Bool :=
  let L := (N + 2) / 3
  let R := (2 * N) / 3
  (List.range (R - L + 1)).any fun t =>
    let k := L + t
    let r := (k * s) % N
    decide (L ≤ r ∧ r ≤ R)

private lemma small_two_runner_dec :
    ∀ N ∈ List.range 33, ∀ s ∈ List.range 17,
      3 ≤ N → 2 ≤ s → s ≤ N / 2 →
      ¬ (N = 5 ∧ s = 2) → ¬ (N = 13 ∧ s = 5) →
      ¬ (¬ (3 ∣ N) ∧ (s = 2 ∨ 2 * s + 1 = N)) →
      checkSmallTwoRunner N s = true := by
  decide

/-- Discrete 2-runner lemma: for `N ≥ 3` and `2 ≤ s ≤ N / 2` outside the excluded
configurations `(5, 2)`, `(13, 5)`, and `3 ∤ N` with `s = 2` or `2s + 1 = N`, there exists
`k` such that both `k % N` and `(k * s) % N` lie in `[N/3, 2N/3]`. -/
lemma exists_two_runner {N s : ℕ} (hN : 3 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N / 2)
    (h5 : ¬ (N = 5 ∧ s = 2)) (h13 : ¬ (N = 13 ∧ s = 5))
    (h4 : ¬ (¬ (3 ∣ N) ∧ (s = 2 ∨ 2 * s + 1 = N))) :
    ∃ k : ℕ, (N ≤ 3 * (k % N) ∧ 3 * (k % N) ≤ 2 * N) ∧
      (N ≤ 3 * ((k * s) % N) ∧ 3 * ((k * s) % N) ≤ 2 * N) := by
  set L := (N + 2) / 3
  set R := (2 * N) / 3
  have hLR_iff : ∀ r : ℕ, r < N → ((N ≤ 3 * r ∧ 3 * r ≤ 2 * N) ↔ (L ≤ r ∧ r ≤ R)) := by
    intro r hr; simp only [L, R]; omega
  suffices h : ∃ k : ℕ, (L ≤ k ∧ k ≤ R) ∧ (L ≤ (k * s) % N ∧ (k * s) % N ≤ R) by
    rcases h with ⟨k, ⟨hk1, hk2⟩, hks⟩
    have hkN : k < N := by simp only [R] at hk2; omega
    refine ⟨k, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt hkN, hLR_iff k hkN]; exact ⟨hk1, hk2⟩
    · rw [hLR_iff _ (Nat.mod_lt _ (by omega))]; exact hks
  by_cases hsmall : N < 33
  · have hchk := small_two_runner_dec N (List.mem_range.mpr hsmall) s
      (List.mem_range.mpr (by omega)) hN hs1 hs2 h5 h13 h4
    simp only [checkSmallTwoRunner, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    rcases hchk with ⟨t, ht, hlo, hhi⟩
    exact ⟨L + t, ⟨by omega, by omega⟩, hlo, hhi⟩
  · have hN33 : 33 ≤ N := by omega
    by_cases h3s : 3 ∣ N ∧ ¬ (3 ∣ s)
    · rcases h3s with ⟨⟨q, hq⟩, h3ns⟩
      refine ⟨q, ⟨by omega, by omega⟩, ?_⟩
      have hsmod : s % 3 = 1 ∨ s % 3 = 2 := by omega
      have hqs_lt : q * (s % 3) < N := by
        rcases hsmod with h1 | h2
        · rw [h1]; omega
        · rw [h2]; omega
      have hqs : (q * s) % N = q * (s % 3) := by
        have hdiv : s = 3 * (s / 3) + s % 3 := (Nat.div_add_mod s 3).symm
        calc (q * s) % N = (q * (3 * (s / 3) + s % 3)) % N := by rw [← hdiv]
          _ = (q * (s % 3) + (s / 3) * N) % N := by rw [hq]; congr 1; ring
          _ = (q * (s % 3)) % N := Nat.add_mul_mod_self_right _ _ _
          _ = q * (s % 3) := Nat.mod_eq_of_lt hqs_lt
      rw [hqs]
      rcases hsmod with h1 | h2
      · rw [h1]; omega
      · rw [h2]; omega
    · have hsne2 : s ≠ 2 := by
        intro h2; subst h2
        by_cases h3 : 3 ∣ N
        · exact h3s ⟨h3, by omega⟩
        · exact h4 ⟨h3, Or.inl rfl⟩
      have h2s1 : 2 * s + 1 ≠ N := by
        intro heq
        by_cases h3 : 3 ∣ N
        · exact h3s ⟨h3, by omega⟩
        · exact h4 ⟨h3, Or.inr heq⟩
      set m := N / 3
      have hm : 11 ≤ m := by omega
      have hLR : L ≤ R := by omega
      have hRN : R < N := by omega
      by_cases hsm : s ≤ m
      · have hhit := exists_hit_interval_fwd (by omega : 0 < N) hLR hRN
          (by omega : s ≤ R - L + 1) (R - L) (L * s) (by
            by_cases hin : L ≤ (L * s) % N ∧ (L * s) % N ≤ R
            · exact Or.inl hin
            · right
              have hx : (L * s) % N < N := Nat.mod_lt _ (by omega)
              have hleB : (L + N - (L * s) % N) % N ≤ N - (R - L + 1) := by
                by_cases hlt : (L * s) % N < L
                · have : L + N - (L * s) % N = (L - (L * s) % N) + N := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                · rw [Nat.mod_eq_of_lt (by omega)]; omega
              have h3m : N - (R - L + 1) ≤ (R - L) * s := by
                have h3 : 3 ≤ s := by omega
                have hmul : (R - L) * 3 ≤ (R - L) * s := Nat.mul_le_mul_left _ h3
                omega
              omega)
        rcases hhit with ⟨t, ht, hlo, hhi⟩
        refine ⟨L + t, ⟨by omega, by omega⟩, ?_⟩
        have heq : (L + t) * s = L * s + t * s := by ring
        rw [heq]; exact ⟨hlo, hhi⟩
      · set d := N - 2 * s
        have hd_le : d ≤ R - L + 1 := by omega
        by_cases hd0 : d = 0
        · have hN2s : N = 2 * s := by omega
          by_cases hodd : L % 2 = 1
          · refine ⟨L, ⟨by omega, by omega⟩, ?_⟩
            have hLs : (L * s) % N = s := by
              have hL2 : L = 2 * (L / 2) + 1 := by omega
              have heq : L * s = s + (L / 2) * N := by
                rw [hN2s]
                conv_lhs => rw [hL2]
                ring
              rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hLs]; omega
          · refine ⟨L + 1, ⟨by omega, by omega⟩, ?_⟩
            have hLs : ((L + 1) * s) % N = s := by
              have hL2 : L = 2 * (L / 2) := by omega
              have heq : (L + 1) * s = s + (L / 2) * N := by
                rw [hN2s]
                conv_lhs => rw [hL2]
                ring
              rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hLs]; omega
        · have hd2 : 2 ≤ d := by omega
          have h2s_eq : 2 * s = N - d := by omega
          by_cases hd5 : 5 ≤ d
          · set steps := (R - L) / 2
            have hhit := exists_hit_interval_bwd (by omega : 0 < N) hLR hRN hd_le
              steps (L * s) (by
                by_cases hin : L ≤ (L * s) % N ∧ (L * s) % N ≤ R
                · exact Or.inl hin
                · right
                  have hx : (L * s) % N < N := Nat.mod_lt _ (by omega)
                  have hleB : ((L * s) % N + N - R) % N ≤ N - (R - L + 1) := by
                    by_cases hgt : R < (L * s) % N
                    · have : (L * s) % N + N - R = ((L * s) % N - R) + N := by omega
                      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                    · rw [Nat.mod_eq_of_lt (by omega)]; omega
                  have h5m : N - (R - L + 1) ≤ steps * d := by
                    have hmul : steps * 5 ≤ steps * d := Nat.mul_le_mul_left _ hd5
                    omega
                  omega)
            rcases hhit with ⟨t, ht, hlo, hhi⟩
            refine ⟨L + 2 * t, ⟨by omega, by omega⟩, ?_⟩
            have heq : (L + 2 * t) * s = L * s + t * (N - d) := by
              rw [← h2s_eq]; ring
            rw [heq]; exact ⟨hlo, hhi⟩
          · set steps := (R - L - 1) / 2
            have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
            have hstep_bound : N - (R - L + 1) - s ≤ steps * d := by
              rcases hd_cases with hd | hd | hd
              · rw [hd]; omega
              · rw [hd]; omega
              · rw [hd]; omega
            set x₀ := (L * s) % N
            set x₁ := ((L + 1) * s) % N
            by_cases hin0 : L ≤ x₀ ∧ x₀ ≤ R
            · exact ⟨L, ⟨by omega, by omega⟩, hin0⟩
            · by_cases hin1 : L ≤ x₁ ∧ x₁ ≤ R
              · exact ⟨L + 1, ⟨by omega, by omega⟩, hin1⟩
              · set b₀ := (x₀ + N - R) % N
                set b₁ := (x₁ + N - R) % N
                have hx0 : x₀ < N := Nat.mod_lt _ (by omega)
                have hx1 : x₁ < N := Nat.mod_lt _ (by omega)
                have hb0_le : b₀ ≤ N - (R - L + 1) := by
                  by_cases hgt : R < x₀
                  · have : x₀ + N - R = (x₀ - R) + N := by omega
                    rw [show b₀ = (x₀ + N - R) % N from rfl, this, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [show b₀ = (x₀ + N - R) % N from rfl, Nat.mod_eq_of_lt (by omega)]; omega
                have hb1_le : b₁ ≤ N - (R - L + 1) := by
                  by_cases hgt : R < x₁
                  · have : x₁ + N - R = (x₁ - R) + N := by omega
                    rw [show b₁ = (x₁ + N - R) % N from rfl, this, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [show b₁ = (x₁ + N - R) % N from rfl, Nat.mod_eq_of_lt (by omega)]; omega
                have hb1_eq : b₁ = (b₀ + s) % N := by
                  have hx1_eq : x₁ = (x₀ + s) % N := by
                    calc x₁ = ((L + 1) * s) % N := rfl
                      _ = (L * s + s) % N := by congr 1; ring
                      _ = (x₀ + s) % N := by rw [← Nat.mod_add_mod]
                  have h1 : (x₁ + N - R) % N = ((x₀ + N - R) + s) % N := by
                    calc (x₁ + N - R) % N
                        = (x₁ + (N - R)) % N := by congr 1; omega
                      _ = ((x₀ + s) % N + (N - R)) % N := by rw [hx1_eq]
                      _ = ((x₀ + s) + (N - R)) % N := by rw [Nat.mod_add_mod]
                      _ = ((x₀ + N - R) + s) % N := by congr 1; omega
                  rw [show b₁ = (x₁ + N - R) % N from rfl, h1, ← Nat.mod_add_mod]
                have hmin : b₀ ≤ steps * d ∨ b₁ ≤ steps * d := by
                  by_cases hwrap : b₀ + s < N
                  · left
                    rw [Nat.mod_eq_of_lt hwrap] at hb1_eq
                    omega
                  · right
                    have hmod : (b₀ + s) % N = b₀ + s - N := by
                      have h1 : b₀ + s = (b₀ + s - N) + N := by omega
                      conv_lhs => rw [h1]
                      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [hmod] at hb1_eq
                    omega
                rcases hmin with hle0 | hle1
                · have hhit := exists_hit_interval_bwd (by omega : 0 < N) hLR hRN hd_le
                    steps (L * s) (Or.inr hle0)
                  rcases hhit with ⟨t, ht, hlo, hhi⟩
                  refine ⟨L + 2 * t, ⟨by omega, by omega⟩, ?_⟩
                  have heq : (L + 2 * t) * s = L * s + t * (N - d) := by
                    rw [← h2s_eq]; ring
                  rw [heq]; exact ⟨hlo, hhi⟩
                · have hhit := exists_hit_interval_bwd (by omega : 0 < N) hLR hRN hd_le
                    steps ((L + 1) * s) (Or.inr hle1)
                  rcases hhit with ⟨t, ht, hlo, hhi⟩
                  refine ⟨L + 1 + 2 * t, ⟨by omega, by omega⟩, ?_⟩
                  have heq : (L + 1 + 2 * t) * s = (L + 1) * s + t * (N - d) := by
                    rw [← h2s_eq]; ring
                  rw [heq]; exact ⟨hlo, hhi⟩

end

end Papers.arxiv_2511_03028
