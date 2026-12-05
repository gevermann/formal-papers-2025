module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import Papers.arxiv_2508_16323.TorusRealization

import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferit Öztürk, "Curves on surfaces with
   prescribed pairwise intersection numbers", arXiv:2508.16323,
   https://arxiv.org/abs/2508.16323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# `k`-Farey Graph Cliques, Column Valuations, and Reduced Plücker Relations

Establishes Section 2.4 (`Remark L639`, `Lemma alldiv`) and Section 2.5 (`⊠ ↔ □`) results of
`arXiv:2508.16323v1` (`kesisen.tex`) under standard Lean axioms:

## Main declarations
- `kFareyGraph`, `kFareyGraph_adj`, `not_hasSquare_const_scheme4`, `kFareyGraph_clique_le_three`,
  `kFareyGraph_isClique_card_le_three`: `k`-Farey graph and universal `≤ 3` clique bound for
  `0 < k` (`Remark L639`).
- `alldiv_pos`, `alldiv_le`, `alldiv_cases`: column valuation lemma (`Lemma alldiv`) for repaired
  `nuJ` and complete 4-case `p`-adic valuation classification on `4`-schemes.
- `plucker_five_term`, `hasSquare_iff_hasBsquare`: five-term Plücker syzygy and equivalence of
  `(□)` and `(⊠)` (`kesisen.tex:814-824`).

## Formalization Notes
- `nuJ` uses the repaired index bound `1 ≤ i ≤ 3` (`i < j`).
- `alldiv_cases` corrects `Lemma alldiv` (`kesisen.tex:669-673`) by permitting `u = v` and adding
  `(u; ν_l, ν_l; ν_l, ν_l, v)` with `u ≥ ν_l < v` (which the paper itself invokes at line 688).
-/

public section

namespace Papers.arxiv_2508_16323

open TopologicalSpace

/-! ### 1. The `k`-Farey Graph and Clique Bounds (`0 < k`) -/

/-- The `k`-Farey graph `kFareyGraph k` on `PrimitiveSlope`: distinct primitive integer slopes
`(p, q)` and `(r, s)` are adjacent iff `|p * s - q * r| = k`. -/
def kFareyGraph (k : ℤ) : SimpleGraph PrimitiveSlope where
  Adj u w := u ≠ w ∧ |u.1.1 * w.1.2 - u.1.2 * w.1.1| = k
  symm := ⟨fun u w ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rw [show w.1.1 * u.1.2 - w.1.2 * u.1.1 = -(u.1.1 * w.1.2 - u.1.2 * w.1.1) by ring, abs_neg]
    exact h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `kFareyGraph`. -/
@[simp]
theorem kFareyGraph_adj {k : ℤ} {u w : PrimitiveSlope} :
    (kFareyGraph k).Adj u w ↔ u ≠ w ∧ |u.1.1 * w.1.2 - u.1.2 * w.1.1| = k := Iff.rfl

/-- Constant nonzero `4`-schemes fail the Grassmann–Plücker condition `HasSquare`. -/
theorem not_hasSquare_const_scheme4 {k : ℤ} (hk : k ≠ 0) :
    ¬ HasSquare (NScheme.scheme4 k k k k k k) := by
  intro hsq
  have h := (hasSquare_def _).mp hsq 0 1 2 3 (by decide) (by decide) (by decide)
  rw [pluckerQuad_def] at h
  simp only [NScheme.scheme4_01, NScheme.scheme4_02, NScheme.scheme4_03,
    NScheme.scheme4_12, NScheme.scheme4_13, NScheme.scheme4_23] at h
  exact hk (mul_self_eq_zero.mp (by linarith))

/-- No four primitive slopes form a clique in `kFareyGraph k` for `0 < k`. -/
theorem kFareyGraph_clique_le_three {k : ℤ} (hk : 0 < k) (v : Fin 4 → PrimitiveSlope) :
    ¬ (∀ i j, i ≠ j → (kFareyGraph k).Adj (v i) (v j)) := by
  intro hadj
  let d : Fin 4 → Fin 4 → ℤ := fun i j ↦ (v i).1.1 * (v j).1.2 - (v i).1.2 * (v j).1.1
  have hpl : d 0 1 * d 2 3 - d 0 2 * d 1 3 + d 0 3 * d 1 2 = 0 := by dsimp only [d]; ring
  have hsq : ∀ i j a b : Fin 4, i ≠ j → a ≠ b →
      d i j * d a b = k * k ∨ d i j * d a b = -(k * k) := fun i j a b hij hab ↦ by
    refine (abs_eq (mul_nonneg hk.le hk.le)).mp ?_
    rw [abs_mul, (kFareyGraph_adj.mp (hadj i j hij)).2, (kFareyGraph_adj.mp (hadj a b hab)).2]
  have hk2 : 0 < k * k := mul_pos hk hk
  rcases hsq 0 1 2 3 (by decide) (by decide) with h1 | h1 <;>
  rcases hsq 0 2 1 3 (by decide) (by decide) with h2 | h2 <;>
  rcases hsq 0 3 1 2 (by decide) (by decide) with h3 | h3 <;>
  · rw [h1, h2, h3] at hpl; linarith

/-- Any finite clique in `kFareyGraph k` (`0 < k`) has cardinality at most `3`. -/
theorem kFareyGraph_isClique_card_le_three {k : ℤ} (hk : 0 < k) {s : Finset PrimitiveSlope}
    (hs : (kFareyGraph k).IsClique (s : Set PrimitiveSlope)) : s.card ≤ 3 := by
  by_contra hlt
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ s.card)
  let e : Fin 4 ≃ t := (Finset.equivFinOfCardEq ht).symm
  exact kFareyGraph_clique_le_three hk (fun i ↦ (e i).1) fun i j hij ↦
    hs (hts (e i).2) (hts (e j).2) fun heq ↦ hij (e.injective (Subtype.ext heq))

/-! ### 2. `p`-adic Valuation Helpers and Lemma `alldiv` -/

private lemma allnz {N : ℕ} {m : NScheme N} (hnz : m.AllNonzero) {i j : Fin N}
    (hij : i < j) : m i j ≠ 0 := (m.allNonzero_def.mp hnz) hij

private lemma fin_ne_of_val {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

/-- `padicValNat p (Int.gcd a b)` equals `min (padicValInt p a) (padicValInt p b)` for nonzero
`a, b`. -/
theorem padicValNat_gcd_eq_min {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (Int.gcd a b) = min (padicValInt p a) (padicValInt p b) := by
  have hgcd : Int.gcd a b ≠ 0 := Int.gcd_ne_zero_left ha
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]; apply le_antisymm
  · rw [le_min_iff]
    have hdvd : ∀ z : ℤ, z ≠ 0 → (Int.gcd a b : ℤ) ∣ z →
        multiplicity p (Int.gcd a b) ≤ padicValInt p z := fun z hz hdz ↦ by
      have hd := (Int.natCast_dvd.mpr (pow_multiplicity_dvd p _)).trans hdz
      rw [Int.natCast_pow] at hd
      exact ((padicValInt_dvd_iff_of_ne_one hp.ne_one _ z).mp hd).resolve_left hz
    exact ⟨hdvd a ha (Int.gcd_dvd_left a b), hdvd b hb (Int.gcd_dvd_right a b)⟩
  · have hm : (p : ℤ) ^ min (padicValInt p a) (padicValInt p b) ∣ a ∧
        (p : ℤ) ^ min (padicValInt p a) (padicValInt p b) ∣ b :=
      ⟨(pow_dvd_pow (p : ℤ) (min_le_left _ _)).trans (padicValInt_dvd a),
       (pow_dvd_pow (p : ℤ) (min_le_right _ _)).trans (padicValInt_dvd b)⟩
    have hd : ((p ^ min (padicValInt p a) (padicValInt p b) : ℕ) : ℤ) ∣ (Int.gcd a b : ℤ) := by
      rw [Int.natCast_pow]; exact Int.dvd_coe_gcd hm.1 hm.2
    exact (multiplicity_dvd_iff_le hgcd).mp (Int.natCast_dvd_natCast.mp hd)

/-- `padicValInt p (-a) = padicValInt p a`. -/
theorem padicValInt_neg_eq (p : ℕ) (a : ℤ) : padicValInt p (-a) = padicValInt p a := by
  simp [padicValInt]

/-- A nonzero multiple of prime `p` has positive `p`-adic valuation. -/
theorem padicValInt_pos_of_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0)
    (hd : (p : ℤ) ∣ a) : 0 < padicValInt p a :=
  ((padicValInt_dvd_iff_of_ne_one hp.ne_one 1 a).mp (by simpa using hd)).resolve_left ha

/-- `(p : ℤ) ^ c ∣ a` whenever `c ≤ padicValInt p a`. -/
theorem dvd_pow_of_le_padicValInt {p c : ℕ} {a : ℤ} (hc : c ≤ padicValInt p a) :
    (p : ℤ) ^ c ∣ a := (pow_dvd_pow (p : ℤ) hc).trans (padicValInt_dvd a)

/-- Divisibility by `p ∣ d` passes across remainder `z % d`. -/
theorem int_dvd_emod_iff {p d z : ℤ} (hd : p ∣ d) : p ∣ z % d ↔ p ∣ z := by
  have h := Int.emod_add_mul_ediv z d
  refine ⟨fun hz ↦ by rw [← h]; exact dvd_add hz (dvd_mul_of_dvd_left hd _), fun hz ↦ ?_⟩
  have hsub := dvd_sub hz (dvd_mul_of_dvd_left hd (z / d))
  rwa [show z - d * (z / d) = z % d by linarith [h]] at hsub

/-- Valuation equality of the three pairwise minima on any distinct triple under `HasTriangle`. -/
theorem triangle_padicValInt {N : ℕ} {m : NScheme N} (htri : HasTriangle m)
    (hnz : m.AllNonzero) {p : ℕ} (hp : p.Prime) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (padicValInt p (m a b)) (padicValInt p (m a c)) =
        min (padicValInt p (m a b)) (padicValInt p (m b c)) ∧
      min (padicValInt p (m a b)) (padicValInt p (m b c)) =
        min (padicValInt p (m a c)) (padicValInt p (m b c)) := by
  obtain ⟨h1, h2⟩ := (hasTriangle_iff_all m).mp htri a b c
  have h1' := congrArg (padicValNat p) h1; have h2' := congrArg (padicValNat p) h2
  rw [padicValNat_gcd_eq_min hp (m.allNonzero_ne hnz hab) (m.allNonzero_ne hnz hac),
    padicValNat_gcd_eq_min hp (m.allNonzero_ne hnz hab) (m.allNonzero_ne hnz hbc)] at h1'
  rw [padicValNat_gcd_eq_min hp (m.allNonzero_ne hnz hab) (m.allNonzero_ne hnz hbc),
    padicValNat_gcd_eq_min hp (m.allNonzero_ne hnz hac) (m.allNonzero_ne hnz hbc)] at h2'
  exact ⟨h1', h2'⟩

/-- Express `nuL p m` as `min (padicValInt p (m 0 1)) (padicValInt p (m 0 2))` for `3 ≤ N`. -/
theorem nuL_eq_min {N : ℕ} (hN : 3 ≤ N) {m : NScheme N} (hnz : m.AllNonzero)
    {p : ℕ} (hp : p.Prime) :
    nuL p m = min (padicValInt p (m ⟨0, by omega⟩ ⟨1, by omega⟩))
      (padicValInt p (m ⟨0, by omega⟩ ⟨2, by omega⟩)) := by
  rw [nuL_def, g123_eq_of_le m hN]
  exact padicValNat_gcd_eq_min hp (allnz hnz (by simp [Fin.lt_def]))
    (allnz hnz (by simp [Fin.lt_def]))

/-- Express `nuJ p m j` as the 3-entry column minimum for `3 ≤ j`. -/
theorem nuJ_eq_min_ge_three {N : ℕ} (hN : 3 ≤ N) (m : NScheme N) (p : ℕ)
    {j : Fin N} (hj : 3 ≤ j.val) :
    nuJ p m j = min (padicValInt p (m ⟨0, by omega⟩ j))
      (min (padicValInt p (m ⟨1, by omega⟩ j)) (padicValInt p (m ⟨2, by omega⟩ j))) := by
  rw [nuJ_def]; have hj1 : j.val ≠ 1 := by omega
  have hj2 : j.val ≠ 2 := by omega
  simp [hN, hj1, hj2, hj]

private abbrev TriMin (p : ℕ) {N : ℕ} (m : NScheme N) (a b c : Fin N) : Prop :=
  min (padicValInt p (m a b)) (padicValInt p (m a c)) =
      min (padicValInt p (m a b)) (padicValInt p (m b c)) ∧
    min (padicValInt p (m a b)) (padicValInt p (m b c)) =
      min (padicValInt p (m a c)) (padicValInt p (m b c))

private lemma triangle_vals_ge_three {N : ℕ} (hN : 3 ≤ N) {m : NScheme N} (htri : HasTriangle m)
    (hnz : m.AllNonzero) {p : ℕ} (hp : p.Prime) {j : Fin N} (hj : 3 ≤ j.val) :
    TriMin p m ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
    TriMin p m ⟨0, by omega⟩ ⟨1, by omega⟩ j ∧
    TriMin p m ⟨0, by omega⟩ ⟨2, by omega⟩ j ∧
    TriMin p m ⟨1, by omega⟩ ⟨2, by omega⟩ j :=
  ⟨triangle_padicValInt htri hnz hp (fin_ne_of_val (by simp))
     (fin_ne_of_val (by simp)) (fin_ne_of_val (by simp)),
   triangle_padicValInt htri hnz hp (fin_ne_of_val (by simp))
     (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega)),
   triangle_padicValInt htri hnz hp (fin_ne_of_val (by simp))
     (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega)),
   triangle_padicValInt htri hnz hp (fin_ne_of_val (by simp))
     (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega))⟩

/-- Column positivity (`Lemma alldiv (a)`): if `p ∣ g123 m` and at least one of `m_{0j}, m_{1j},
m_{2j}` (`3 ≤ j`) has positive `p`-adic valuation, then `nuJ p m j > 0`. -/
theorem alldiv_pos {N : ℕ} (hN : 3 ≤ N) {m : NScheme N} (htri : HasTriangle m)
    (hnz : m.AllNonzero) {p : ℕ} (hp : p.Prime) (hdiv : p ∣ g123 m)
    {j : Fin N} (hj : 3 ≤ j.val)
    (hex : ∃ i : Fin 3, 0 < padicValInt p (m ⟨i.val, by omega⟩ j)) :
    0 < nuJ p m j := by
  have hnuL_pos : 0 < nuL p m := by
    rw [nuL_def, Nat.padicValNat_def]
    have hg_ne : g123 m ≠ 0 := by
      rw [g123_eq_of_le m hN]; exact Int.gcd_ne_zero_left (allnz hnz (by simp [Fin.lt_def]))
    exact Nat.pos_of_ne_zero (Nat.multiplicity_eq_zero_iff.not.mpr (by
      push Not; exact ⟨hp.ne_one, hg_ne, hdiv⟩))
  rw [nuL_eq_min hN hnz hp] at hnuL_pos
  obtain ⟨ht012, ht01j, ht02j, ht12j⟩ := triangle_vals_ge_three hN htri hnz hp hj
  dsimp only [TriMin] at ht012 ht01j ht02j ht12j; rw [nuJ_eq_min_ge_three hN m p hj]
  rcases hex with ⟨i, hpos⟩; fin_cases i <;> dsimp only at hpos <;> omega

/-- Column minimum lemma (`Lemma alldiv (b)`): for `3 ≤ j`, if some `m_{ij}` (`i < 3`) has
`p`-adic valuation strictly exceeding `nuL p m`, then `nuJ p m j = nuL p m`; otherwise all three
valuations `padicValInt p (m i j)` coincide with `nuJ p m j` and are at most `nuL p m`. -/
theorem alldiv_le {N : ℕ} (hN : 3 ≤ N) {m : NScheme N} (htri : HasTriangle m)
    (hnz : m.AllNonzero) {p : ℕ} (hp : p.Prime) {j : Fin N} (hj : 3 ≤ j.val) :
    ((∃ i : Fin 3, nuL p m < padicValInt p (m ⟨i.val, by omega⟩ j)) →
      nuJ p m j = nuL p m) ∧
    ((∀ i : Fin 3, padicValInt p (m ⟨i.val, by omega⟩ j) ≤ nuL p m) →
      nuJ p m j ≤ nuL p m ∧
      ∀ i : Fin 3, padicValInt p (m ⟨i.val, by omega⟩ j) = nuJ p m j) := by
  have hnuL := nuL_eq_min hN hnz hp
  obtain ⟨ht012, ht01j, ht02j, ht12j⟩ := triangle_vals_ge_three hN htri hnz hp hj
  dsimp only [TriMin] at ht012 ht01j ht02j ht12j; have hnuJ := nuJ_eq_min_ge_three hN m p hj
  constructor
  · rintro ⟨i, hlt⟩; rw [hnuJ, hnuL]; rw [hnuL] at hlt
    fin_cases i <;> dsimp only at hlt <;> omega
  · intro hle
    have h0 : padicValInt p (m ⟨0, by omega⟩ j) ≤ nuL p m := hle 0
    have h1 : padicValInt p (m ⟨1, by omega⟩ j) ≤ nuL p m := hle 1
    have h2 : padicValInt p (m ⟨2, by omega⟩ j) ≤ nuL p m := hle 2
    rw [hnuL] at h0 h1 h2; rw [hnuJ]; refine ⟨by rw [hnuL]; omega, fun i ↦ ?_⟩
    fin_cases i <;> [change padicValInt p (m ⟨0, by omega⟩ j) = _;
      change padicValInt p (m ⟨1, by omega⟩ j) = _;
      change padicValInt p (m ⟨2, by omega⟩ j) = _] <;> omega

private lemma nuL_perm_eq_of_tri {p : ℕ} {m : NScheme 4} (htri : HasTriangle m)
    {σ : Equiv.Perm (Fin 4)} (h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2)
    (h1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2) (h2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2) :
    nuL p (m.perm σ) = nuL p m := by
  rw [nuL_def, nuL_def, g123_eq_of_le (m.perm σ) (by decide), g123_eq_of_le m (by decide)]
  congr 1; simp only [NScheme.perm_apply]
  change Int.gcd (m (σ 0) (σ 1)) (m (σ 0) (σ 2)) = Int.gcd (m 0 1) (m 0 2)
  have ht := (hasTriangle_iff_all m).mp htri
  have h01_12 : Int.gcd (m 0 1) (m 1 2) = Int.gcd (m 0 1) (m 0 2) := (ht 0 1 2).1.symm
  have h012_eq : ∀ a b : Fin 4, a ≠ b → (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) →
      ∀ c : Fin 4, a ≠ c → b ≠ c → (c = 0 ∨ c = 1 ∨ c = 2) →
      Int.gcd (m a b) (m a c) = Int.gcd (m 0 1) (m 0 2) := by
    intro a b hab ha hb c hac hbc hc
    have h02_12 : Int.gcd (m 0 2) (m 1 2) = Int.gcd (m 0 1) (m 0 2) :=
      (ht 0 1 2).2.symm.trans (ht 0 1 2).1.symm
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl
    all_goals
      first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | rfl
        | exact Int.gcd_comm (m 0 2) (m 0 1)
        | (rw [m.skew 0 1, Int.neg_gcd]; exact h01_12)
        | (rw [m.skew 0 1, Int.gcd_neg, Int.gcd_comm (m 1 2) (m 0 1)]; exact h01_12)
        | (rw [m.skew 0 2, m.skew 1 2, Int.neg_gcd, Int.gcd_neg, Int.gcd_comm (m 1 2) (m 0 2)];
           exact h02_12)
        | (rw [m.skew 1 2, m.skew 0 2, Int.neg_gcd, Int.gcd_neg]; exact h02_12)
  exact h012_eq (σ 0) (σ 1) (fun e ↦ absurd (σ.injective e) (by decide)) h0 h1 (σ 2)
    (fun e ↦ absurd (σ.injective e) (by decide)) (fun e ↦ absurd (σ.injective e) (by decide)) h2

private lemma alldiv_nat_classify {ν v01 v02 v12 v03 v13 v23 : ℕ}
    (h02 : v02 = ν) (h12 : v12 = ν) (h01 : ν ≤ v01)
    (ht013 : min v01 v03 = min v01 v13 ∧ min v01 v13 = min v03 v13)
    (ht023 : min v02 v03 = min v02 v23 ∧ min v02 v23 = min v03 v23)
    (ht123 : min v12 v13 = min v12 v23 ∧ min v12 v23 = min v13 v23) :
    (v03 = ν ∧ v13 = ν ∧ ν < v23) ∨
    (ν < v03 ∧ v03 = v13 ∧ v03 ≤ v01 ∧ v23 = ν) ∨
    (ν ≤ v01 ∧ v01 = v13 ∧ v13 ≤ v03 ∧ v23 = ν) ∨
    (ν ≤ v01 ∧ v01 = v03 ∧ v03 ≤ v13 ∧ v23 = ν) ∨
    (v03 ≤ ν ∧ v03 = v13 ∧ v03 = v23) := by
  by_cases hlt : v03 ≤ ν ∧ v03 = v13 ∧ v03 = v23
  · exact Or.inr (Or.inr (Or.inr (Or.inr hlt)))
  · have hge : ν ≤ v03 ∧ ν ≤ v13 ∧ ν ≤ v23 := by omega
    by_cases h23 : ν < v23
    · exact Or.inl ⟨by omega, by omega, h23⟩
    · have hv23 : v23 = ν := by omega
      by_cases heq01 : v03 = v13
      · by_cases hle : v03 ≤ v01
        · by_cases hgt : ν < v03
          · exact Or.inr (Or.inl ⟨hgt, heq01, hle, hv23⟩)
          · exfalso; omega
        · exfalso; omega
      · by_cases hle13 : v13 ≤ v03
        · exact Or.inr (Or.inr (Or.inl ⟨h01, by omega, hle13, hv23⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, by omega, by omega, hv23⟩)))

/-- Complete valuation classification (`Lemma alldiv (b)`, repaired from `kesisen.tex:669-673`):
up to a permutation `σ` of `{0, 1, 2}` fixing `3`, `m' := m.perm σ` has `nuL p m' = nuL p m`,
`padicValInt p (m' 0 2) = padicValInt p (m' 1 2) = ν`, `ν ≤ padicValInt p (m' 0 1)`, and falls
into one of four exhaustive valuation patterns `(m' 0 1; m' 0 2, m' 1 2; m' 0 3, m' 1 3, m' 2 3)`:
`(u; ν, ν; ν, ν, v)` (`ν ≤ u, ν < v`), `(u; ν, ν; v, v, ν)` (`ν < v ≤ u`),
`(v; ν, ν; u, v, ν)` (`ν ≤ v ≤ u`), or `(u; ν, ν; w, w, w)` (`w ≤ ν ≤ u`). -/
theorem alldiv_cases {m : NScheme 4} (htri : HasTriangle m) (hnz : m.AllNonzero)
    {p : ℕ} (hp : p.Prime) :
    ∃ σ : Equiv.Perm (Fin 4), σ 3 = 3 ∧ nuL p (m.perm σ) = nuL p m ∧
      let m' := m.perm σ; let ν := nuL p m
      let v01 := padicValInt p (m' 0 1); let v02 := padicValInt p (m' 0 2)
      let v12 := padicValInt p (m' 1 2); let v03 := padicValInt p (m' 0 3)
      let v13 := padicValInt p (m' 1 3); let v23 := padicValInt p (m' 2 3)
      v02 = ν ∧ v12 = ν ∧ ν ≤ v01 ∧
        ((v03 = ν ∧ v13 = ν ∧ ν < v23) ∨
         (ν < v03 ∧ v03 = v13 ∧ v03 ≤ v01 ∧ v23 = ν) ∨
         (ν ≤ v01 ∧ v01 = v13 ∧ v13 ≤ v03 ∧ v23 = ν) ∨
         (v03 ≤ ν ∧ v03 = v13 ∧ v03 = v23)) := by
  have ht0 := triangle_padicValInt htri hnz hp (by decide : (0 : Fin 4) ≠ 1)
    (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2)
  have hnu := nuL_eq_min (by decide) hnz hp
  change nuL p m = min (padicValInt p (m 0 1)) (padicValInt p (m 0 2)) at hnu
  have hex₁ : ∃ τ : Equiv.Perm (Fin 4),
      (τ 0 = 0 ∨ τ 0 = 1 ∨ τ 0 = 2) ∧ (τ 1 = 0 ∨ τ 1 = 1 ∨ τ 1 = 2) ∧
      (τ 2 = 0 ∨ τ 2 = 1 ∨ τ 2 = 2) ∧ τ 3 = 3 ∧
      padicValInt p (m.perm τ 0 2) = nuL p m ∧
      padicValInt p (m.perm τ 1 2) = nuL p m ∧
      nuL p m ≤ padicValInt p (m.perm τ 0 1) := by
    by_cases h02 : padicValInt p (m 0 2) = nuL p m
    · by_cases h12 : padicValInt p (m 1 2) = nuL p m
      · exact ⟨1, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), rfl,
          by simpa using h02, by simpa using h12,
          by rw [NScheme.perm_one, hnu]; exact min_le_left _ _⟩
      · refine ⟨Equiv.swap 0 2, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl,
          by decide, ?_, ?_, ?_⟩
        · simp only [NScheme.perm_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          rw [m.skew 0 2, padicValInt_neg_eq, h02]
        · simp only [NScheme.perm_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
            (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2)]
          rw [m.skew 0 1, padicValInt_neg_eq, hnu]; rw [hnu] at h02 h12; omega
        · simp only [NScheme.perm_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
            (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2)]
          rw [m.skew 1 2, padicValInt_neg_eq, hnu]; omega
    · refine ⟨Equiv.swap 1 2, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
        by decide, ?_, ?_, ?_⟩
      · simp only [NScheme.perm_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2)]
        rw [hnu] at h02 ⊢; omega
      · simp only [NScheme.perm_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        rw [m.skew 1 2, padicValInt_neg_eq, hnu]; rw [hnu] at h02; omega
      · simp only [NScheme.perm_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2)]
        rw [hnu]; omega
  obtain ⟨τ, hτ0, hτ1, hτ2, hτ3, hτ02, hτ12, hτ01⟩ := hex₁
  let m₁ := m.perm τ; have htri₁ := htri.perm τ; have hnz₁ := hnz.perm τ
  have hnu₁ : nuL p m₁ = nuL p m := nuL_perm_eq_of_tri htri hτ0 hτ1 hτ2
  obtain ⟨_, ht013, ht023, ht123⟩ := triangle_vals_ge_three (by decide) htri₁ hnz₁ hp (j := 3)
    (by decide)
  change min (padicValInt p (m₁ 0 1)) (padicValInt p (m₁ 0 3)) =
      min (padicValInt p (m₁ 0 1)) (padicValInt p (m₁ 1 3)) ∧
    min (padicValInt p (m₁ 0 1)) (padicValInt p (m₁ 1 3)) =
      min (padicValInt p (m₁ 0 3)) (padicValInt p (m₁ 1 3)) at ht013
  change min (padicValInt p (m₁ 0 2)) (padicValInt p (m₁ 0 3)) =
      min (padicValInt p (m₁ 0 2)) (padicValInt p (m₁ 2 3)) ∧
    min (padicValInt p (m₁ 0 2)) (padicValInt p (m₁ 2 3)) =
      min (padicValInt p (m₁ 0 3)) (padicValInt p (m₁ 2 3)) at ht023
  change min (padicValInt p (m₁ 1 2)) (padicValInt p (m₁ 1 3)) =
      min (padicValInt p (m₁ 1 2)) (padicValInt p (m₁ 2 3)) ∧
    min (padicValInt p (m₁ 1 2)) (padicValInt p (m₁ 2 3)) =
      min (padicValInt p (m₁ 1 3)) (padicValInt p (m₁ 2 3)) at ht123
  rcases alldiv_nat_classify hτ02 hτ12 hτ01 ht013 ht023 ht123 with
    h | h | h | h | h
  · exact ⟨τ, hτ3, hnu₁, hτ02, hτ12, hτ01, Or.inl h⟩
  · exact ⟨τ, hτ3, hnu₁, hτ02, hτ12, hτ01, Or.inr (Or.inl h)⟩
  · exact ⟨τ, hτ3, hnu₁, hτ02, hτ12, hτ01, Or.inr (Or.inr (Or.inl h))⟩
  · have hsw2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hsw3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    refine ⟨τ * Equiv.swap 0 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hsw3, hτ3]
    · refine nuL_perm_eq_of_tri htri ?_ ?_ ?_ <;> rw [Equiv.Perm.mul_apply]
      · simpa using hτ1
      · simpa using hτ0
      · simpa [hsw2] using hτ2
    · rw [NScheme.perm_mul, NScheme.perm_apply, Equiv.swap_apply_left, hsw2]; exact hτ12
    · rw [NScheme.perm_mul, NScheme.perm_apply, Equiv.swap_apply_right, hsw2]; exact hτ02
    · rw [NScheme.perm_mul, NScheme.perm_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      change nuL p m ≤ padicValInt p (m₁ 1 0)
      rw [m₁.skew 0 1, padicValInt_neg_eq]; exact hτ01
    · have hp_eq : ∀ i j : Fin 4,
          (m.perm (τ * Equiv.swap 0 1)) i j = m₁ (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
        intro i j; rw [NScheme.perm_mul, NScheme.perm_apply]
      simp only [hp_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, hsw2, hsw3, m₁.skew 0 1,
        padicValInt_neg_eq]
      exact Or.inr (Or.inr (Or.inl h))
  · exact ⟨τ, hτ3, hnu₁, hτ02, hτ12, hτ01, Or.inr (Or.inr (Or.inr h))⟩

/-! ### 3. Five-Term Plücker Identity and `HasSquare ↔ HasBsquare` -/

/-- Five-term Plücker syzygy for any `5` indices in an `NScheme`. -/
theorem plucker_five_term {N : ℕ} (m : NScheme N) (a b c d e : Fin N) :
    m a e * pluckerQuad m a b c d - m a d * pluckerQuad m a b c e +
      m a c * pluckerQuad m a b d e - m a b * pluckerQuad m a c d e = 0 := by
  simp only [pluckerQuad_def]; ring

/-- For an `NScheme N` with all entries nonzero, the full Grassmann–Plücker condition `HasSquare`
is equivalent to the reduced Plücker condition `HasBsquare`. -/
theorem hasSquare_iff_hasBsquare {N : ℕ} {m : NScheme N} (hnz : m.AllNonzero) :
    HasSquare m ↔ HasBsquare m := by
  constructor
  · intro hsq; rw [hasBsquare_def]; intro i j hi hj
    exact (hasSquare_def m).mp hsq ⟨0, Nat.zero_lt_of_lt j.isLt⟩ i
      ⟨i.val + 1, Nat.lt_trans hj j.isLt⟩ j
      (by simp only [Fin.lt_def]; exact hi) (by simp only [Fin.lt_def]; omega)
      (by simp only [Fin.lt_def]; exact hj)
  · intro hbsq; rw [hasBsquare_def] at hbsq
    have hstep0 : ∀ (d : ℕ) (j k l : Fin N), 0 < j.val → j < k → k < l →
        k.val - j.val ≤ d → pluckerQuad m ⟨0, Nat.zero_lt_of_lt l.isLt⟩ j k l = 0 := by
      intro d; induction d with
      | zero => intro j k l _ hjk _ hle; exfalso; have : j.val < k.val := hjk; omega
      | succ d ih =>
        intro j k l hj hjk hkl hle
        have hjkl : j.val + 1 < l.val := by simp only [Fin.lt_def] at hjk hkl; omega
        by_cases hsucc : k.val = j.val + 1
        · have hk_eq : k = ⟨j.val + 1, by omega⟩ := Fin.ext hsucc
          rw [hk_eq]; exact hbsq j l hj hjkl
        · let z : Fin N := ⟨0, Nat.zero_lt_of_lt l.isLt⟩; let j' : Fin N := ⟨j.val + 1, by omega⟩
          have h1 := hbsq j k hj (by simp only [Fin.lt_def] at hjk; omega)
          have h2 := hbsq j l hj hjkl
          have h3 := ih j' k l (by simp [j']) (by simp only [Fin.lt_def, j']; omega) hkl
            (by simp [j']; omega)
          have hmul : m z j' * pluckerQuad m z j k l = 0 := by
            linear_combination plucker_five_term m z j j' k l - m z l * h1 + m z k * h2 + m z j * h3
          exact (mul_eq_zero.mp hmul).resolve_left
            (allnz hnz (by simp only [Fin.lt_def, z, j']; omega))
    have h0all : ∀ j k l : Fin N, 0 < j.val → j < k → k < l →
        pluckerQuad m ⟨0, Nat.zero_lt_of_lt l.isLt⟩ j k l = 0 :=
      fun j k l hj hjk hkl ↦ hstep0 (k.val - j.val) j k l hj hjk hkl le_rfl
    rw [hasSquare_def]; intro i j k l hij hjk hkl
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, Nat.zero_lt_of_lt l.isLt⟩ := Fin.ext hi0
      rw [hi_eq]; exact h0all j k l (by simp only [Fin.lt_def] at hij; omega) hjk hkl
    · let z : Fin N := ⟨0, Nat.zero_lt_of_lt l.isLt⟩; have hi_pos : 0 < i.val := by omega
      have h1 : pluckerQuad m i z j k = 0 := by
        rw [pluckerQuad_swap_12, h0all i j k hi_pos hij hjk, neg_zero]
      have h2 : pluckerQuad m i z j l = 0 := by
        rw [pluckerQuad_swap_12, h0all i j l hi_pos hij (lt_trans hjk hkl), neg_zero]
      have h3 : pluckerQuad m i z k l = 0 := by
        rw [pluckerQuad_swap_12, h0all i k l hi_pos (lt_trans hij hjk) hkl, neg_zero]
      have hmul : m i z * pluckerQuad m i j k l = 0 := by
        linear_combination -plucker_five_term m i z j k l + m i l * h1 - m i k * h2 + m i j * h3
      exact (mul_eq_zero.mp hmul).resolve_left
        (m.allNonzero_ne hnz (fin_ne_of_val (by simp [z]; omega)))

end Papers.arxiv_2508_16323
