module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szil\' ard Gy. R\' ev\' esz, Imre Z. Ruzsa,
   "Densitometria I. Discrete groups", arXiv:2511.18064, https://arxiv.org/abs/2511.18064.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18064.Defs
public import Papers.arxiv_2511_18064.RestrictedAdditivity
public import Papers.arxiv_2511_18064.Tiles
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Commarginality, `ℓ¹`-Commarginality, and Limit-Commarginality

This module formalizes Section 4 ("Commarginality") of Sz. Gy. Révész and I. Z. Ruzsa,
*Densitometria I. Discrete groups* (`arXiv:2511.18064v1`, `banach-ruzsa-v4.tex` lines 395–544):

* `Papers.arxiv_2511_18064.IsCommarginal`: **Definition 4.1** (commarginality `f ~ f'` on
  `ℓ^∞(G, ℝ)`).
* `Papers.arxiv_2511_18064.IsCommarginal.refl`, `Papers.arxiv_2511_18064.IsCommarginal.symm`,
  `Papers.arxiv_2511_18064.IsCommarginal.trans`, `Papers.arxiv_2511_18064.IsCommarginal.smul`,
  `Papers.arxiv_2511_18064.IsCommarginal.add`: **Theorem 4.2** (commarginality is an equivalence
  relation compatible with linear operations).
* `Papers.arxiv_2511_18064.IsCommarginal.upperMean_eq`,
  `Papers.arxiv_2511_18064.IsCommarginal.lowerMean_eq`: **Theorem 4.3** (`\label{commcomp}`,
  commarginality is compatible with any upper or lower mean).
* `Papers.arxiv_2511_18064.IsL1Commarginal`: **Definition 4.5** (`ℓ¹`-commarginality `f ~₁ f'`).
* `Papers.arxiv_2511_18064.IsLimitCommarginal`: **Definition 4.6** (limit-commarginality
  `f ~_lim f'`).
* `Papers.arxiv_2511_18064.IsCommarginal.isL1Commarginal`,
  `Papers.arxiv_2511_18064.IsL1Commarginal.isLimitCommarginal`: **Statement 4.7**
  (`f ~ f' → f ~₁ f' → f ~_lim f'`).
* `Papers.arxiv_2511_18064.IsLimitCommarginal.exists_isCommarginal_tendsto`,
  `Papers.arxiv_2511_18064.isLimitCommarginal_iff_exists_isCommarginal_tendsto`: **Statement 4.8**
  (`\label{asym}`, asymmetric form of limit-commarginality).
* `Papers.arxiv_2511_18064.IsL1Commarginal.refl`, `.symm`, `.trans`, `.smul`, `.add`,
  `.upperMean_eq`, `.lowerMean_eq` and `Papers.arxiv_2511_18064.IsLimitCommarginal.refl`, `.symm`,
  `.trans`, `.smul`, `.add`, `.upperMean_eq`, `.lowerMean_eq`: **Theorem 4.9** (`\label{limcomm}`,
  both `ℓ¹`-commarginality and limit-commarginality are equivalence relations compatible with linear
  operations and with any upper or lower mean).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter
open scoped ENNReal Pointwise Topology lp

variable {G : Type*} [AddCommGroup G]

/-! ### Definition 4.1: Commarginality -/

/-- **Definition 4.1** (`banach-ruzsa-v4.tex` lines 401–409):
Two bounded functions `f, f' : ℓ^∞(G, ℝ)` are *commarginal* (`f ~ f'`) if there exist a bounded
function `F : G × G → ℝ` and a finite set `B : Finset G` such that `F (x, y) ≠ 0` implies
`x - y ∈ B`, and `∑' y, F (x, y) = f x` for all `x` and `∑' x, F (x, y) = f' y` for all `y`. -/
def IsCommarginal (f f' : ℓ^∞(G, ℝ)) : Prop :=
  ∃ (F : G × G → ℝ) (B : Finset G),
    BddAbove (range fun p : G × G ↦ |F p|) ∧
    (∀ x y : G, F (x, y) ≠ 0 → x - y ∈ B) ∧
    (∀ x : G, ∑' y : G, F (x, y) = f x) ∧
    (∀ y : G, ∑' x : G, F (x, y) = f' y)

theorem isCommarginal_def (f f' : ℓ^∞(G, ℝ)) :
    IsCommarginal f f' =
      ∃ (F : G × G → ℝ) (B : Finset G),
        BddAbove (range fun p : G × G ↦ |F p|) ∧
        (∀ x y : G, F (x, y) ≠ 0 → x - y ∈ B) ∧
        (∀ x : G, ∑' y : G, F (x, y) = f x) ∧
        (∀ y : G, ∑' x : G, F (x, y) = f' y) := by
  rfl

@[simp]
theorem isCommarginal_iff {f f' : ℓ^∞(G, ℝ)} :
    IsCommarginal f f' ↔
      ∃ (F : G × G → ℝ) (B : Finset G),
        BddAbove (range fun p : G × G ↦ |F p|) ∧
        (∀ x y : G, F (x, y) ≠ 0 → x - y ∈ B) ∧
        (∀ x : G, ∑' y : G, F (x, y) = f x) ∧
        (∀ y : G, ∑' x : G, F (x, y) = f' y) :=
  Iff.rfl

private def subLeftEmbedding (x : G) : G ↪ G where
  toFun b := x - b
  inj' _ _ h := sub_right_injective h

private def addRightEmbedding (y : G) : G ↪ G where
  toFun b := b + y
  inj' _ _ h := add_left_injective y h

private theorem summable_snd_of_support {F : G × G → ℝ} {B : Finset G}
    (hsupp : ∀ x y : G, F (x, y) ≠ 0 → x - y ∈ B) (x : G) :
    Summable fun y : G ↦ F (x, y) := by
  refine summable_of_ne_finset_zero (s := B.map (subLeftEmbedding x)) fun y hy ↦ ?_
  by_contra hne
  apply hy
  rw [Finset.mem_map]
  exact ⟨x - y, hsupp x y hne, sub_sub_cancel x y⟩

private theorem summable_fst_of_support {F : G × G → ℝ} {B : Finset G}
    (hsupp : ∀ x y : G, F (x, y) ≠ 0 → x - y ∈ B) (y : G) :
    Summable fun x : G ↦ F (x, y) := by
  refine summable_of_ne_finset_zero (s := B.map (addRightEmbedding y)) fun x hx ↦ ?_
  by_contra hne
  apply hx
  rw [Finset.mem_map]
  exact ⟨x - y, hsupp x y hne, sub_add_cancel x y⟩

private theorem tsum_snd_eq_sum_sub {F : G × G → ℝ} {B : Finset G}
    (hsupp : ∀ x y : G, F (x, y) ≠ 0 → x - y ∈ B) (x : G) :
    (∑' y : G, F (x, y)) = ∑ b ∈ B, F (x, x - b) := by
  rw [tsum_eq_sum (s := B.map (subLeftEmbedding x))]
  · rw [Finset.sum_map]
    rfl
  · intro y hy
    by_contra hne
    apply hy
    rw [Finset.mem_map]
    exact ⟨x - y, hsupp x y hne, sub_sub_cancel x y⟩

private theorem tsum_fst_eq_sum_add {F : G × G → ℝ} {B : Finset G}
    (hsupp : ∀ x y : G, F (x, y) ≠ 0 → x - y ∈ B) (y : G) :
    (∑' x : G, F (x, y)) = ∑ b ∈ B, F (b + y, y) := by
  rw [tsum_eq_sum (s := B.map (addRightEmbedding y))]
  · rw [Finset.sum_map]
    rfl
  · intro x hx
    by_contra hne
    apply hx
    rw [Finset.mem_map]
    exact ⟨x - y, hsupp x y hne, sub_add_cancel x y⟩

/-- Finite-sum characterization of commarginality (`banach-ruzsa-v4.tex` lines 404–408). -/
theorem isCommarginal_iff_finset {f f' : ℓ^∞(G, ℝ)} :
    IsCommarginal f f' ↔
      ∃ (F : G × G → ℝ) (B : Finset G),
        BddAbove (range fun p : G × G ↦ |F p|) ∧
        (∀ x y : G, F (x, y) ≠ 0 → x - y ∈ B) ∧
        (∀ x : G, (∑ b ∈ B, F (x, x - b)) = f x) ∧
        (∀ y : G, (∑ b ∈ B, F (b + y, y)) = f' y) := by
  constructor
  · rintro ⟨F, B, hbdd, hsupp, h₁, h₂⟩
    refine ⟨F, B, hbdd, hsupp, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [← tsum_snd_eq_sum_sub hsupp x, h₁ x]
    · rw [← tsum_fst_eq_sum_add hsupp y, h₂ y]
  · rintro ⟨F, B, hbdd, hsupp, h₁, h₂⟩
    refine ⟨F, B, hbdd, hsupp, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [tsum_snd_eq_sum_sub hsupp x, h₁ x]
    · rw [tsum_fst_eq_sum_add hsupp y, h₂ y]

/-- Every translate `translate t f` is commarginal to `f`. -/
theorem isCommarginal_translate (t : G) (f : ℓ^∞(G, ℝ)) :
    IsCommarginal (translate t f) f := by
  classical
  rw [isCommarginal_iff_finset]
  refine ⟨fun p ↦ if p.2 = p.1 + t then f p.2 else 0, {-t}, ⟨‖f‖, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    dsimp only
    split_ifs
    · exact abs_apply_le_norm f p.2
    · rw [abs_zero]
      exact norm_nonneg f
  · intro x y hne
    by_cases h : y = x + t
    · rw [h, sub_add_eq_sub_sub, sub_self, zero_sub, Finset.mem_singleton]
    · simp [h] at hne
  · intro x
    simp
  · intro y
    simp

/-! ### Theorem 4.2: Equivalence and linear compatibility of commarginality -/

/-- **Theorem 4.2 (a)** (`banach-ruzsa-v4.tex` line 415): `f ~ f`. -/
theorem IsCommarginal.refl (f : ℓ^∞(G, ℝ)) : IsCommarginal f f := by
  simpa using isCommarginal_translate (0 : G) f

/-- **Theorem 4.2 (b)** (`banach-ruzsa-v4.tex` line 417): if `f ~ f'`, then `f' ~ f`. -/
theorem IsCommarginal.symm {f f' : ℓ^∞(G, ℝ)} (h : IsCommarginal f f') :
    IsCommarginal f' f := by
  classical
  obtain ⟨F, B, ⟨M, hM⟩, hsupp, h₁, h₂⟩ := h
  refine ⟨fun p ↦ F (p.2, p.1), -B, ⟨M, ?_⟩, ?_, h₂, h₁⟩
  · rintro _ ⟨p, rfl⟩
    exact hM ⟨(p.2, p.1), rfl⟩
  · intro x y hne
    rw [Finset.mem_neg]
    exact ⟨y - x, hsupp y x hne, by abel⟩

/-- **Theorem 4.2 (d)** (`banach-ruzsa-v4.tex` line 421): if `f ~ f'`, then `c • f ~ c • f'`. -/
theorem IsCommarginal.smul {f f' : ℓ^∞(G, ℝ)} (c : ℝ) (h : IsCommarginal f f') :
    IsCommarginal (c • f) (c • f') := by
  rw [isCommarginal_iff_finset] at h ⊢
  obtain ⟨F, B, ⟨M, hM⟩, hsupp, h₁, h₂⟩ := h
  refine ⟨fun p ↦ c * F p, B, ⟨|c| * max M 0, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hM ⟨p, rfl⟩).trans (le_max_left M 0)) (abs_nonneg c)
  · intro x y hne
    exact hsupp x y (right_ne_zero_of_mul hne)
  · intro x
    rw [← Finset.mul_sum, h₁ x]
    rfl
  · intro y
    rw [← Finset.mul_sum, h₂ y]
    rfl

/-- **Theorem 4.2 (e)** (`banach-ruzsa-v4.tex` line 423):
if `f ~ f'` and `g ~ g'`, then `f + g ~ f' + g'`. -/
theorem IsCommarginal.add {f f' g g' : ℓ^∞(G, ℝ)}
    (hf : IsCommarginal f f') (hg : IsCommarginal g g') :
    IsCommarginal (f + g) (f' + g') := by
  classical
  obtain ⟨F₁, B₁, ⟨M₁, hM₁⟩, hsupp₁, h₁₁, h₁₂⟩ := hf
  obtain ⟨F₂, B₂, ⟨M₂, hM₂⟩, hsupp₂, h₂₁, h₂₂⟩ := hg
  refine ⟨fun p ↦ F₁ p + F₂ p, B₁ ∪ B₂, ⟨M₁ + M₂, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (abs_add_le _ _).trans (add_le_add (hM₁ ⟨p, rfl⟩) (hM₂ ⟨p, rfl⟩))
  · intro x y hne
    rw [Finset.mem_union]
    by_cases h1 : F₁ (x, y) = 0
    · right
      apply hsupp₂ x y
      intro h2
      apply hne
      dsimp only
      rw [h1, h2, add_zero]
    · left
      exact hsupp₁ x y h1
  · intro x
    rw [(summable_snd_of_support hsupp₁ x).tsum_add (summable_snd_of_support hsupp₂ x),
      h₁₁ x, h₂₁ x]
    rfl
  · intro y
    rw [(summable_fst_of_support hsupp₁ y).tsum_add (summable_fst_of_support hsupp₂ y),
      h₁₂ y, h₂₂ y]
    rfl

theorem IsCommarginal.neg {f f' : ℓ^∞(G, ℝ)} (h : IsCommarginal f f') :
    IsCommarginal (-f) (-f') := by
  simpa using h.smul (-1 : ℝ)

theorem IsCommarginal.sub {f f' g g' : ℓ^∞(G, ℝ)}
    (hf : IsCommarginal f f') (hg : IsCommarginal g g') :
    IsCommarginal (f - g) (f' - g') := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsCommarginal.add_const {f f' : ℓ^∞(G, ℝ)} (c : ℝ) (h : IsCommarginal f f') :
    IsCommarginal (f + const G c) (f' + const G c) :=
  h.add (IsCommarginal.refl (const G c))

theorem IsCommarginal.finset_sum {ι : Type*} (s : Finset ι) {f f' : ι → ℓ^∞(G, ℝ)}
    (h : ∀ i ∈ s, IsCommarginal (f i) (f' i)) :
    IsCommarginal (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using IsCommarginal.refl (0 : ℓ^∞(G, ℝ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Step 1 of **Theorem 4.2 (c)** (`banach-ruzsa-v4.tex` lines 426–434):
transitivity of commarginality when `f'` is bounded below by `c > 0`. -/
private theorem isCommarginal_trans_of_pos {f f' f'' : ℓ^∞(G, ℝ)} {c : ℝ}
    (hc : 0 < c) (hf' : ∀ y : G, c ≤ f' y)
    (h₁ : IsCommarginal f f') (h₂ : IsCommarginal f' f'') :
    IsCommarginal f f'' := by
  classical
  obtain ⟨F, B, ⟨M, hM⟩, hsupp, hF₁, hF₂⟩ := h₁
  obtain ⟨F', B', ⟨M', hM'⟩, hsupp', hF'₁, hF'₂⟩ := h₂
  have hf'_ne : ∀ y : G, f' y ≠ 0 := fun y ↦ ne_of_gt (hc.trans_le (hf' y))
  let F'' : G × G → ℝ := fun p ↦ ∑' y : G, F (p.1, y) * F' (y, p.2) / f' y
  have hF''_eq₁ : ∀ x z : G,
      F'' (x, z) = ∑ b ∈ B, F (x, x - b) * F' (x - b, z) / f' (x - b) := by
    intro x z
    exact tsum_snd_eq_sum_sub (F := fun p ↦ F (p.1, p.2) * F' (p.2, z) / f' p.2)
      (fun u y hne ↦ hsupp u y (fun h0 ↦ hne (by simp [h0]))) x
  have hF''_eq₂ : ∀ x z : G,
      F'' (x, z) = ∑ b' ∈ B', F (x, b' + z) * F' (b' + z, z) / f' (b' + z) := by
    intro x z
    exact tsum_fst_eq_sum_add (F := fun p ↦ F (x, p.1) * F' (p.1, p.2) / f' p.1)
      (fun y v hne ↦ hsupp' y v (fun h0 ↦ hne (by simp [h0]))) z
  refine ⟨F'', B + B', ⟨(B.card : ℝ) * (max M 0 * max M' 0 / c), ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, z⟩, rfl⟩
    dsimp only
    rw [hF''_eq₁ x z]
    calc
      |∑ b ∈ B, F (x, x - b) * F' (x - b, z) / f' (x - b)|
          ≤ ∑ b ∈ B, |F (x, x - b) * F' (x - b, z) / f' (x - b)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ B, (max M 0 * max M' 0 / c) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [abs_div, abs_mul, abs_of_pos (hc.trans_le (hf' (x - b)))]
        have h1 : |F (x, x - b)| ≤ max M 0 := (hM ⟨(x, x - b), rfl⟩).trans (le_max_left M 0)
        have h2 : |F' (x - b, z)| ≤ max M' 0 := (hM' ⟨(x - b, z), rfl⟩).trans (le_max_left M' 0)
        calc
          |F (x, x - b)| * |F' (x - b, z)| / f' (x - b)
              ≤ (max M 0 * max M' 0) / f' (x - b) :=
            div_le_div_of_nonneg_right
              (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right M 0))
              (hc.le.trans (hf' (x - b)))
          _ ≤ (max M 0 * max M' 0) / c :=
            div_le_div_of_nonneg_left (mul_nonneg (le_max_right M 0) (le_max_right M' 0))
              hc (hf' (x - b))
      _ = (B.card : ℝ) * (max M 0 * max M' 0 / c) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  · intro x z hne
    have ⟨y, hy⟩ : ∃ y : G, F (x, y) * F' (y, z) / f' y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by simp [F'', hall])
    have hFy : F (x, y) ≠ 0 := fun h0 ↦ hy (by simp [h0])
    have hF'y : F' (y, z) ≠ 0 := fun h0 ↦ hy (by simp [h0])
    have hxz : x - z = (x - y) + (y - z) := by abel
    rw [hxz]
    exact Finset.add_mem_add (hsupp x y hFy) (hsupp' y z hF'y)
  · intro x
    simp_rw [hF''_eq₁ x]
    have hsum_z : ∀ b ∈ B, Summable (fun z : G ↦ F (x, x - b) * F' (x - b, z) / f' (x - b)) := by
      intro b _
      have heq : (fun z : G ↦ F (x, x - b) * F' (x - b, z) / f' (x - b)) =
          fun z : G ↦ (F (x, x - b) / f' (x - b)) * F' (x - b, z) := by
        ext z; ring
      rw [heq]
      exact (summable_snd_of_support hsupp' (x - b)).mul_left _
    rw [Summable.tsum_finsetSum hsum_z]
    have hterm : ∀ b ∈ B,
        (∑' z : G, F (x, x - b) * F' (x - b, z) / f' (x - b)) = F (x, x - b) := by
      intro b _
      have heq : (fun z : G ↦ F (x, x - b) * F' (x - b, z) / f' (x - b)) =
          fun z : G ↦ (F (x, x - b) / f' (x - b)) * F' (x - b, z) := by
        ext z; ring
      rw [heq, tsum_mul_left, hF'₁ (x - b), div_mul_cancel₀ _ (hf'_ne (x - b))]
    rw [Finset.sum_congr rfl hterm, ← tsum_snd_eq_sum_sub hsupp x, hF₁ x]
  · intro z
    simp_rw [fun x ↦ hF''_eq₂ x z]
    have hsum_x : ∀ b' ∈ B',
        Summable (fun x : G ↦ F (x, b' + z) * F' (b' + z, z) / f' (b' + z)) := by
      intro b' _
      have heq : (fun x : G ↦ F (x, b' + z) * F' (b' + z, z) / f' (b' + z)) =
          fun x : G ↦ F (x, b' + z) * (F' (b' + z, z) / f' (b' + z)) := by
        ext x; ring
      rw [heq]
      exact (summable_fst_of_support hsupp (b' + z)).mul_right _
    rw [Summable.tsum_finsetSum hsum_x]
    have hterm : ∀ b' ∈ B',
        (∑' x : G, F (x, b' + z) * F' (b' + z, z) / f' (b' + z)) = F' (b' + z, z) := by
      intro b' _
      have heq : (fun x : G ↦ F (x, b' + z) * F' (b' + z, z) / f' (b' + z)) =
          fun x : G ↦ F (x, b' + z) * (F' (b' + z, z) / f' (b' + z)) := by
        ext x; ring
      rw [heq, tsum_mul_right, hF₂ (b' + z), mul_div_cancel₀ _ (hf'_ne (b' + z))]
    rw [Finset.sum_congr rfl hterm, ← tsum_fst_eq_sum_add hsupp' z, hF'₂ z]

/-- **Theorem 4.2 (c)** (`banach-ruzsa-v4.tex` lines 419, 426–437):
if `f ~ f'` and `f' ~ f''`, then `f ~ f''`. -/
theorem IsCommarginal.trans {f f' f'' : ℓ^∞(G, ℝ)}
    (h₁ : IsCommarginal f f') (h₂ : IsCommarginal f' f'') :
    IsCommarginal f f'' := by
  let C : ℝ := ‖f'‖ + 1
  have hpos : ∀ y : G, (1 : ℝ) ≤ (f' + const G C) y := fun y ↦ by
    have hy := neg_norm_le_apply f' y
    simp only [lp.coeFn_add, Pi.add_apply, const_apply, C]
    linarith
  have h12 := isCommarginal_trans_of_pos one_pos hpos (h₁.add_const C) (h₂.add_const C)
  have hsub := h12.add_const (-C)
  have hf : (f + const G C) + const G (-C) = f := by ext x; simp
  have hf'' : (f'' + const G C) + const G (-C) = f'' := by ext x; simp
  rwa [hf, hf''] at hsub

/-! ### Theorem 4.3: Compatibility of commarginality with upper and lower means -/

/-- Positive-kernel case of **Theorem 4.3** (`banach-ruzsa-v4.tex` lines 452–468):
if `F ≥ 0` witnesses `IsCommarginal f f'`, then `Mbar f ≤ Mbar f'` for any upper mean `Mbar`. -/
private theorem upperMean_le_of_isCommarginal_nonneg {f f' : ℓ^∞(G, ℝ)}
    {F : G × G → ℝ} {B : Finset G}
    (hF_nonneg : ∀ x y : G, 0 ≤ F (x, y))
    (hsupp : ∀ x y : G, F (x, y) ≠ 0 → x - y ∈ B)
    (h₁ : ∀ x : G, ∑' y : G, F (x, y) = f x)
    (h₂ : ∀ y : G, ∑' x : G, F (x, y) = f' y)
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    Mbar f ≤ Mbar f' := by
  classical
  have hf'_nonneg : ∀ y : G, 0 ≤ f' y := fun y ↦ by
    rw [← h₂ y]
    exact tsum_nonneg fun x ↦ hF_nonneg x y
  have hMf'_nonneg : 0 ≤ Mbar f' := hM.nonneg_of_nonneg hf'_nonneg
  have h_eps : ∀ ε : ℝ, 0 < ε → Mbar f ≤ Mbar f' + ε * Mbar f' := by
    intro ε hε
    obtain ⟨C, hC_ne, hBC⟩ := exists_finset_card_add_div_lt B hε
    let g : ℓ^∞(G, ℝ) := ∑ t ∈ C, translate (-t) f
    let g' : ℓ^∞(G, ℝ) := ∑ u ∈ B + C, translate (-u) f'
    have hle : ∀ x : G, g x ≤ g' x := fun x ↦ by
      simp only [g, g', lp.coeFn_sum, Finset.sum_apply, translate_apply, ← sub_eq_add_neg]
      have hfx : ∀ t ∈ C, f (x - t) = ∑ u ∈ B + C, F (x - t, x - u) := by
        intro t ht
        rw [← h₁ (x - t)]
        rw [tsum_eq_sum (s := (B + C).map (subLeftEmbedding x))]
        · rw [Finset.sum_map]
          rfl
        · intro y hy
          by_contra hne
          apply hy
          rw [Finset.mem_map]
          refine ⟨(x - t - y) + t, Finset.add_mem_add (hsupp (x - t) y hne) ht, ?_⟩
          change x - (x - t - y + t) = y
          abel
      rw [Finset.sum_congr rfl hfx, Finset.sum_comm]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← h₂ (x - u)]
      have hmap : (∑ t ∈ C, F (x - t, x - u)) =
          ∑ z ∈ C.map (subLeftEmbedding x), F (z, x - u) := by
        rw [Finset.sum_map]
        rfl
      rw [hmap]
      exact Summable.sum_le_tsum (C.map (subLeftEmbedding x))
        (fun z _ ↦ hF_nonneg z (x - u)) (summable_fst_of_support hsupp (x - u))
    have hMg : Mbar g = (C.card : ℝ) * Mbar f := by
      have heq : g = ∑ t ∈ C, (1 : ℝ) • translate (-t) f := by
        simp [g]
      have hcard : (∑ _t ∈ C, (1 : ℝ)) = (C.card : ℝ) := by simp
      rw [heq, hM.general_restricted_additivity_finset C (fun _ ↦ (1 : ℝ)) (fun t ↦ -t) f
        (by rw [hcard]; positivity), hcard]
    have hMg' : Mbar g' = ((B + C).card : ℝ) * Mbar f' := by
      have heq : g' = ∑ u ∈ B + C, (1 : ℝ) • translate (-u) f' := by
        simp [g']
      have hcard : (∑ _u ∈ B + C, (1 : ℝ)) = ((B + C).card : ℝ) := by simp
      rw [heq, hM.general_restricted_additivity_finset (B + C) (fun _ ↦ (1 : ℝ)) (fun u ↦ -u) f'
        (by rw [hcard]; positivity), hcard]
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC_ne.card_pos
    have hM_ineq : (C.card : ℝ) * Mbar f ≤ ((B + C).card : ℝ) * Mbar f' := by
      rw [← hMg, ← hMg']
      exact hM.mono hle
    have hdiv : Mbar f ≤ (((B + C).card : ℝ) / (C.card : ℝ)) * Mbar f' := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hC_pos]
      exact hM_ineq
    calc
      Mbar f ≤ (((B + C).card : ℝ) / (C.card : ℝ)) * Mbar f' := hdiv
      _ ≤ (1 + ε) * Mbar f' := mul_le_mul_of_nonneg_right hBC.le hMf'_nonneg
      _ = Mbar f' + ε * Mbar f' := by ring
  by_contra hlt
  push Not at hlt
  by_cases hMf'0 : Mbar f' = 0
  · have h1 := h_eps 1 one_pos
    rw [hMf'0, mul_zero, add_zero] at h1
    linarith
  · have hMf'_pos : 0 < Mbar f' := lt_of_le_of_ne hMf'_nonneg (Ne.symm hMf'0)
    have h1 := h_eps ((Mbar f - Mbar f') / (2 * Mbar f'))
      (div_pos (sub_pos.mpr hlt) (by positivity))
    have h2 : ((Mbar f - Mbar f') / (2 * Mbar f')) * Mbar f' = (Mbar f - Mbar f') / 2 := by
      field_simp
    linarith

/-- Helper: commarginality implies `Mbar f ≤ Mbar f'` via shifting `F` by `c ≥ -inf F` on
`x - y ∈ B` (`banach-ruzsa-v4.tex` lines 469–475). -/
private theorem upperMean_le_of_isCommarginal {f f' : ℓ^∞(G, ℝ)}
    (h : IsCommarginal f f') {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    Mbar f ≤ Mbar f' := by
  classical
  obtain ⟨F, B, ⟨M, hM_bound⟩, hsupp, h₁, h₂⟩ := h
  let c : ℝ := max M 0
  let F₁ : G × G → ℝ := fun p ↦ if p.1 - p.2 ∈ B then F p + c else 0
  have hF₁_nonneg : ∀ x y : G, 0 ≤ F₁ (x, y) := fun x y ↦ by
    dsimp [F₁]
    split_ifs with hxy
    · have habs : |F (x, y)| ≤ c := (hM_bound ⟨(x, y), rfl⟩).trans (le_max_left M 0)
      linarith [neg_le_of_abs_le habs]
    · exact le_rfl
  have hF₁_supp : ∀ x y : G, F₁ (x, y) ≠ 0 → x - y ∈ B := fun x y hne ↦ by
    by_contra hnot
    exact hne (by simp [F₁, hnot])
  have hF₁_marg₁ : ∀ x : G, ∑' y : G, F₁ (x, y) = (f + const G ((B.card : ℝ) * c)) x := by
    intro x
    rw [tsum_snd_eq_sum_sub hF₁_supp x]
    have hsum : (∑ b ∈ B, F₁ (x, x - b)) = (∑ b ∈ B, F (x, x - b)) + (B.card : ℝ) * c := by
      have hcongr : ∀ b ∈ B, F₁ (x, x - b) = F (x, x - b) + c := fun b hb ↦ by
        simp [F₁, hb]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ← tsum_snd_eq_sum_sub hsupp x, h₁ x]
    simp only [lp.coeFn_add, Pi.add_apply, const_apply]
  have hF₁_marg₂ : ∀ y : G, ∑' x : G, F₁ (x, y) = (f' + const G ((B.card : ℝ) * c)) y := by
    intro y
    rw [tsum_fst_eq_sum_add hF₁_supp y]
    have hsum : (∑ b ∈ B, F₁ (b + y, y)) = (∑ b ∈ B, F (b + y, y)) + (B.card : ℝ) * c := by
      have hcongr : ∀ b ∈ B, F₁ (b + y, y) = F (b + y, y) + c := fun b hb ↦ by
        simp [F₁, hb]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ← tsum_fst_eq_sum_add hsupp y, h₂ y]
    simp only [lp.coeFn_add, Pi.add_apply, const_apply]
  have hle := upperMean_le_of_isCommarginal_nonneg hF₁_nonneg hF₁_supp hF₁_marg₁ hF₁_marg₂ hM
  rw [hM.add_const, hM.add_const] at hle
  linarith

/-- **Theorem 4.3** (`\label{commcomp}`, `banach-ruzsa-v4.tex` lines 439–443):
If `f, f' : ℓ^∞(G, ℝ)` are commarginal and `Mbar` is any upper mean, then `Mbar f = Mbar f'`. -/
theorem IsCommarginal.upperMean_eq {f f' : ℓ^∞(G, ℝ)} (h : IsCommarginal f f')
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    Mbar f = Mbar f' :=
  le_antisymm (upperMean_le_of_isCommarginal h hM) (upperMean_le_of_isCommarginal h.symm hM)

/-- **Theorem 4.3** for lower means (`banach-ruzsa-v4.tex` lines 439–443):
If `f, f' : ℓ^∞(G, ℝ)` are commarginal and `Munder` is any lower mean, then
`Munder f = Munder f'`. -/
theorem IsCommarginal.lowerMean_eq {f f' : ℓ^∞(G, ℝ)} (h : IsCommarginal f f')
    {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) :
    Munder f = Munder f' := by
  have h1 := h.neg.upperMean_eq hM.isUpperMean_conjugate
  simp only [conjugateMean_apply, neg_neg, neg_inj] at h1
  exact h1

/-! ### Definitions 4.5 & 4.6: `ℓ¹`-commarginality and limit-commarginality -/

/-- **Definition 4.5** (`banach-ruzsa-v4.tex` lines 480–485):
Two bounded functions `f, f' : ℓ^∞(G, ℝ)` are *`ℓ¹`-commarginal* (`f ~₁ f'`) if there exist a
bounded function `F : G × G → ℝ` and a summable function `h : G → ℝ` such that
`|F (x, y)| ≤ h (x - y)` for all `x, y ∈ G`, `∑' y, F (x, y) = f x` for all `x`, and
`∑' x, F (x, y) = f' y` for all `y`. -/
def IsL1Commarginal (f f' : ℓ^∞(G, ℝ)) : Prop :=
  ∃ (F : G × G → ℝ) (h : G → ℝ),
    BddAbove (range fun p : G × G ↦ |F p|) ∧
    Summable h ∧
    (∀ x y : G, |F (x, y)| ≤ h (x - y)) ∧
    (∀ x : G, ∑' y : G, F (x, y) = f x) ∧
    (∀ y : G, ∑' x : G, F (x, y) = f' y)

theorem isL1Commarginal_def (f f' : ℓ^∞(G, ℝ)) :
    IsL1Commarginal f f' =
      ∃ (F : G × G → ℝ) (h : G → ℝ),
        BddAbove (range fun p : G × G ↦ |F p|) ∧
        Summable h ∧
        (∀ x y : G, |F (x, y)| ≤ h (x - y)) ∧
        (∀ x : G, ∑' y : G, F (x, y) = f x) ∧
        (∀ y : G, ∑' x : G, F (x, y) = f' y) := by
  rfl

@[simp]
theorem isL1Commarginal_iff {f f' : ℓ^∞(G, ℝ)} :
    IsL1Commarginal f f' ↔
      ∃ (F : G × G → ℝ) (h : G → ℝ),
        BddAbove (range fun p : G × G ↦ |F p|) ∧
        Summable h ∧
        (∀ x y : G, |F (x, y)| ≤ h (x - y)) ∧
        (∀ x : G, ∑' y : G, F (x, y) = f x) ∧
        (∀ y : G, ∑' x : G, F (x, y) = f' y) :=
  Iff.rfl

/-- **Definition 4.6** (`banach-ruzsa-v4.tex` lines 487–491):
Two bounded functions `f, f' : ℓ^∞(G, ℝ)` are *limit-commarginal* (`f ~_lim f'`) if there exist
sequences `g, g' : ℕ → ℓ^∞(G, ℝ)` such that `IsCommarginal (g n) (g' n)` for all `n`, and
`g → f` and `g' → f'` uniformly (i.e., in the `ℓ^∞` norm topology). -/
def IsLimitCommarginal (f f' : ℓ^∞(G, ℝ)) : Prop :=
  ∃ g g' : ℕ → ℓ^∞(G, ℝ),
    (∀ n : ℕ, IsCommarginal (g n) (g' n)) ∧
    Tendsto g atTop (𝓝 f) ∧
    Tendsto g' atTop (𝓝 f')

theorem isLimitCommarginal_def (f f' : ℓ^∞(G, ℝ)) :
    IsLimitCommarginal f f' =
      ∃ g g' : ℕ → ℓ^∞(G, ℝ),
        (∀ n : ℕ, IsCommarginal (g n) (g' n)) ∧
        Tendsto g atTop (𝓝 f) ∧
        Tendsto g' atTop (𝓝 f') := by
  rfl

@[simp]
theorem isLimitCommarginal_iff {f f' : ℓ^∞(G, ℝ)} :
    IsLimitCommarginal f f' ↔
      ∃ g g' : ℕ → ℓ^∞(G, ℝ),
        (∀ n : ℕ, IsCommarginal (g n) (g' n)) ∧
        Tendsto g atTop (𝓝 f) ∧
        Tendsto g' atTop (𝓝 f') :=
  Iff.rfl

/-! ### Statement 4.7: `f ~ f' → f ~₁ f' → f ~_lim f'` -/

private theorem summable_snd_of_le_sub {F : G × G → ℝ} {h : G → ℝ}
    (hh : Summable h) (hFh : ∀ x y : G, |F (x, y)| ≤ h (x - y)) (x : G) :
    Summable fun y : G ↦ F (x, y) := by
  have hh_x : Summable fun y : G ↦ h (x - y) := (Equiv.subLeft x).summable_iff.mpr hh
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun y ↦ by simpa [Real.norm_eq_abs] using hFh x y) hh_x)

private theorem summable_fst_of_le_sub {F : G × G → ℝ} {h : G → ℝ}
    (hh : Summable h) (hFh : ∀ x y : G, |F (x, y)| ≤ h (x - y)) (y : G) :
    Summable fun x : G ↦ F (x, y) := by
  have hh_y : Summable fun x : G ↦ h (x - y) := (Equiv.subRight y).summable_iff.mpr hh
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun x ↦ by simpa [Real.norm_eq_abs] using hFh x y) hh_y)

/-- **Statement 4.7 (part 1)** (`banach-ruzsa-v4.tex` lines 494–499):
If `f ~ f'`, then `f ~₁ f'`. -/
theorem IsCommarginal.isL1Commarginal {f f' : ℓ^∞(G, ℝ)} (h : IsCommarginal f f') :
    IsL1Commarginal f f' := by
  classical
  obtain ⟨F, B, ⟨M, hM⟩, hsupp, h₁, h₂⟩ := h
  refine ⟨F, fun z ↦ if z ∈ B then max M 0 else 0, ⟨M, hM⟩, ?_, ?_, h₁, h₂⟩
  · exact summable_of_ne_finset_zero (s := B) fun z hz ↦
      ite_eq_right_iff.mpr fun h ↦ (hz h).elim
  · intro x y
    dsimp only
    by_cases h0 : F (x, y) = 0
    · rw [h0, abs_zero]
      split_ifs
      · exact le_max_right M 0
      · exact le_rfl
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (hsupp x y h0)).elim]
      exact (hM ⟨(x, y), rfl⟩).trans (le_max_left M 0)

/-- **Statement 4.7 (part 2)** (`banach-ruzsa-v4.tex` lines 494–509):
If `f ~₁ f'`, then `f ~_lim f'`. -/
theorem IsL1Commarginal.isLimitCommarginal {f f' : ℓ^∞(G, ℝ)} (h : IsL1Commarginal f f') :
    IsLimitCommarginal f f' := by
  classical
  obtain ⟨F, h₀, ⟨M, hM⟩, hh₀, hFh₀, h₁, h₂⟩ := h
  have hh₀_nonneg : ∀ z : G, 0 ≤ h₀ z := fun z ↦ by
    have := (abs_nonneg (F (z, 0))).trans (hFh₀ z 0)
    simpa using this
  -- For each n : ℕ, choose a finite set B n such that ∑' z, h₀ z - ∑ z ∈ B n, h₀ z < 1 / (n + 1).
  have hex : ∀ n : ℕ, ∃ B : Finset G, (∑' z : G, h₀ z) - (∑ z ∈ B, h₀ z) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hmem : Metric.ball (∑' z : G, h₀ z) (1 / ((n : ℝ) + 1)) ∈ 𝓝 (∑' z : G, h₀ z) :=
      Metric.ball_mem_nhds _ hpos
    obtain ⟨B, hB⟩ := (hh₀.hasSum.eventually hmem).exists
    refine ⟨B, ?_⟩
    rw [Real.dist_eq, abs_sub_comm] at hB
    exact (le_abs_self _).trans_lt hB
  let B : ℕ → Finset G := fun n ↦ Classical.choose (hex n)
  have hB_spec : ∀ n : ℕ, (∑' z : G, h₀ z) - (∑ z ∈ B n, h₀ z) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ Classical.choose_spec (hex n)
  let Fn : ℕ → G × G → ℝ := fun n p ↦ if p.1 - p.2 ∈ B n then F p else 0
  have hFn_supp : ∀ (n : ℕ) (x y : G), Fn n (x, y) ≠ 0 → x - y ∈ B n := by
    intro n x y hne
    by_contra hnot
    exact hne (by simp [Fn, hnot])
  have hgn_bound : ∀ (n : ℕ) (x : G), |∑' y : G, Fn n (x, y)| ≤ ∑' z : G, h₀ z := by
    intro n x
    rw [tsum_snd_eq_sum_sub (hFn_supp n) x]
    calc
      |∑ b ∈ B n, Fn n (x, x - b)| ≤ ∑ b ∈ B n, |Fn n (x, x - b)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ B n, h₀ b := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hFnb : Fn n (x, x - b) = F (x, x - b) := by simp [Fn, hb]
        rw [hFnb]
        simpa using hFh₀ x (x - b)
      _ ≤ ∑' z : G, h₀ z := Summable.sum_le_tsum (B n) (fun z _ ↦ hh₀_nonneg z) hh₀
  have hg'n_bound : ∀ (n : ℕ) (y : G), |∑' x : G, Fn n (x, y)| ≤ ∑' z : G, h₀ z := by
    intro n y
    rw [tsum_fst_eq_sum_add (hFn_supp n) y]
    calc
      |∑ b ∈ B n, Fn n (b + y, y)| ≤ ∑ b ∈ B n, |Fn n (b + y, y)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ B n, h₀ b := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hFnb : Fn n (b + y, y) = F (b + y, y) := by simp [Fn, hb]
        rw [hFnb]
        simpa using hFh₀ (b + y) y
      _ ≤ ∑' z : G, h₀ z := Summable.sum_le_tsum (B n) (fun z _ ↦ hh₀_nonneg z) hh₀
  let g : ℕ → ℓ^∞(G, ℝ) := fun n ↦
    ⟨fun x ↦ ∑' y : G, Fn n (x, y), memℓp_infty ⟨∑' z : G, h₀ z, by
      rintro _ ⟨x, rfl⟩
      simpa [Real.norm_eq_abs] using hgn_bound n x⟩⟩
  let g' : ℕ → ℓ^∞(G, ℝ) := fun n ↦
    ⟨fun y ↦ ∑' x : G, Fn n (x, y), memℓp_infty ⟨∑' z : G, h₀ z, by
      rintro _ ⟨y, rfl⟩
      simpa [Real.norm_eq_abs] using hg'n_bound n y⟩⟩
  refine ⟨g, g', ?_, ?_, ?_⟩
  · intro n
    refine ⟨Fn n, B n, ⟨max M 0, ?_⟩, hFn_supp n, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rintro _ ⟨p, rfl⟩
    dsimp [Fn]
    split_ifs
    · exact (hM ⟨p, rfl⟩).trans (le_max_left M 0)
    · rw [abs_zero]
      exact le_max_right M 0
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ n : ℕ, ‖g n - f‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
      change |g n x - f x| ≤ 1 / ((n : ℝ) + 1)
      rw [abs_sub_comm]
      have hdiff : f x - g n x = ∑' y : G, (F (x, y) - Fn n (x, y)) := by
        change f x - (∑' y : G, Fn n (x, y)) = _
        rw [← h₁ x, ← (summable_snd_of_le_sub hh₀ hFh₀ x).tsum_sub
          (summable_snd_of_support (hFn_supp n) x)]
      rw [hdiff]
      let hn : G → ℝ := fun z ↦ if z ∈ B n then h₀ z else 0
      have hhn_sum : Summable hn :=
        summable_of_ne_finset_zero (s := B n) fun z hz ↦
          ite_eq_right_iff.mpr fun h ↦ (hz h).elim
      have hhn_tsum : (∑' z : G, hn z) = ∑ z ∈ B n, h₀ z := by
        rw [tsum_eq_sum (s := B n)]
        · exact Finset.sum_congr rfl fun z hz ↦
            ite_eq_left_iff.mpr fun hnot ↦ (hnot hz).elim
        · intro z hz
          exact ite_eq_right_iff.mpr fun h ↦ (hz h).elim
      have hdom_sum : Summable (fun y : G ↦ h₀ (x - y) - hn (x - y)) :=
        ((Equiv.subLeft x).summable_iff.mpr hh₀).sub
          ((Equiv.subLeft x).summable_iff.mpr hhn_sum)
      have hpt : ∀ y : G, ‖F (x, y) - Fn n (x, y)‖ ≤ h₀ (x - y) - hn (x - y) := by
        intro y
        rw [Real.norm_eq_abs]
        dsimp [Fn, hn]
        split_ifs with hxy
        · simp
        · rw [sub_zero, sub_zero]
          exact hFh₀ x y
      have habs_sum : Summable (fun y : G ↦ ‖F (x, y) - Fn n (x, y)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom_sum
      calc
        |∑' y : G, (F (x, y) - Fn n (x, y))|
            ≤ ∑' y : G, ‖F (x, y) - Fn n (x, y)‖ := norm_tsum_le_tsum_norm habs_sum
        _ ≤ ∑' y : G, (h₀ (x - y) - hn (x - y)) := habs_sum.tsum_le_tsum hpt hdom_sum
        _ = ∑' z : G, (h₀ z - hn z) :=
          (Equiv.subLeft x).tsum_eq (fun z ↦ h₀ z - hn z)
        _ = (∑' z : G, h₀ z) - ∑ z ∈ B n, h₀ z := by
          rw [hh₀.tsum_sub hhn_sum, hhn_tsum]
        _ ≤ 1 / ((n : ℝ) + 1) := (hB_spec n).le
    refine squeeze_zero (fun n ↦ norm_nonneg (g n - f)) hnorm_le ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ n : ℕ, ‖g' n - f'‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      refine lp.norm_le_of_forall_le (by positivity) fun y ↦ ?_
      change |g' n y - f' y| ≤ 1 / ((n : ℝ) + 1)
      rw [abs_sub_comm]
      have hdiff : f' y - g' n y = ∑' x : G, (F (x, y) - Fn n (x, y)) := by
        change f' y - (∑' x : G, Fn n (x, y)) = _
        rw [← h₂ y, ← (summable_fst_of_le_sub hh₀ hFh₀ y).tsum_sub
          (summable_fst_of_support (hFn_supp n) y)]
      rw [hdiff]
      let hn : G → ℝ := fun z ↦ if z ∈ B n then h₀ z else 0
      have hhn_sum : Summable hn :=
        summable_of_ne_finset_zero (s := B n) fun z hz ↦
          ite_eq_right_iff.mpr fun h ↦ (hz h).elim
      have hhn_tsum : (∑' z : G, hn z) = ∑ z ∈ B n, h₀ z := by
        rw [tsum_eq_sum (s := B n)]
        · exact Finset.sum_congr rfl fun z hz ↦
            ite_eq_left_iff.mpr fun hnot ↦ (hnot hz).elim
        · intro z hz
          exact ite_eq_right_iff.mpr fun h ↦ (hz h).elim
      have hdom_sum : Summable (fun x : G ↦ h₀ (x - y) - hn (x - y)) :=
        ((Equiv.subRight y).summable_iff.mpr hh₀).sub
          ((Equiv.subRight y).summable_iff.mpr hhn_sum)
      have hpt : ∀ x : G, ‖F (x, y) - Fn n (x, y)‖ ≤ h₀ (x - y) - hn (x - y) := by
        intro x
        rw [Real.norm_eq_abs]
        dsimp [Fn, hn]
        split_ifs with hxy
        · simp
        · rw [sub_zero, sub_zero]
          exact hFh₀ x y
      have habs_sum : Summable (fun x : G ↦ ‖F (x, y) - Fn n (x, y)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom_sum
      calc
        |∑' x : G, (F (x, y) - Fn n (x, y))|
            ≤ ∑' x : G, ‖F (x, y) - Fn n (x, y)‖ := norm_tsum_le_tsum_norm habs_sum
        _ ≤ ∑' x : G, (h₀ (x - y) - hn (x - y)) := habs_sum.tsum_le_tsum hpt hdom_sum
        _ = ∑' z : G, (h₀ z - hn z) :=
          (Equiv.subRight y).tsum_eq (fun z ↦ h₀ z - hn z)
        _ = (∑' z : G, h₀ z) - ∑ z ∈ B n, h₀ z := by
          rw [hh₀.tsum_sub hhn_sum, hhn_tsum]
        _ ≤ 1 / ((n : ℝ) + 1) := (hB_spec n).le
    refine squeeze_zero (fun n ↦ norm_nonneg (g' n - f')) hnorm_le ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Statement 4.8: Asymmetric form of limit-commarginality -/

/-- **Statement 4.8** (`\label{asym}`, `banach-ruzsa-v4.tex` lines 511–516):
If `f ~_lim f'`, there is a sequence `fn : ℕ → ℓ^∞(G, ℝ)` such that `IsCommarginal (fn n) f` for
all `n` and `fn → f'` uniformly. -/
theorem IsLimitCommarginal.exists_isCommarginal_tendsto {f f' : ℓ^∞(G, ℝ)}
    (h : IsLimitCommarginal f f') :
    ∃ fn : ℕ → ℓ^∞(G, ℝ), (∀ n : ℕ, IsCommarginal (fn n) f) ∧ Tendsto fn atTop (𝓝 f') := by
  obtain ⟨g, g', hcomm, hg, hg'⟩ := h
  refine ⟨fun n ↦ g' n - g n + f, fun n ↦ ?_, ?_⟩
  · have h1 : IsCommarginal (g' n - g n) 0 := by
      simpa using (hcomm n).symm.sub (IsCommarginal.refl (g n))
    simpa using h1.add (IsCommarginal.refl f)
  · have htend := (hg'.sub hg).add (tendsto_const_nhds (x := f))
    simpa [sub_add_cancel] using htend

/-- Equivalence between symmetric and asymmetric definitions of limit-commarginality
(`banach-ruzsa-v4.tex` lines 511–516). -/
theorem isLimitCommarginal_iff_exists_isCommarginal_tendsto {f f' : ℓ^∞(G, ℝ)} :
    IsLimitCommarginal f f' ↔
      ∃ fn : ℕ → ℓ^∞(G, ℝ), (∀ n : ℕ, IsCommarginal (fn n) f) ∧ Tendsto fn atTop (𝓝 f') := by
  constructor
  · exact IsLimitCommarginal.exists_isCommarginal_tendsto
  · rintro ⟨fn, hcomm, hfn⟩
    exact ⟨fun _ ↦ f, fn, fun n ↦ (hcomm n).symm, tendsto_const_nhds, hfn⟩

/-! ### Theorem 4.9: Equivalence, linear compatibility, and mean compatibility -/

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522):
reflexivity of limit-commarginality. -/
theorem IsLimitCommarginal.refl (f : ℓ^∞(G, ℝ)) : IsLimitCommarginal f f :=
  ⟨fun _ ↦ f, fun _ ↦ f, fun _ ↦ IsCommarginal.refl f, tendsto_const_nhds, tendsto_const_nhds⟩

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522):
symmetry of limit-commarginality. -/
theorem IsLimitCommarginal.symm {f f' : ℓ^∞(G, ℝ)} (h : IsLimitCommarginal f f') :
    IsLimitCommarginal f' f := by
  obtain ⟨g, g', hcomm, hg, hg'⟩ := h
  exact ⟨g', g, fun n ↦ (hcomm n).symm, hg', hg⟩

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 524–527):
transitivity of limit-commarginality, proved via the asymmetric form (**Statement 4.8**). -/
theorem IsLimitCommarginal.trans {f f' f'' : ℓ^∞(G, ℝ)}
    (h₁ : IsLimitCommarginal f f') (h₂ : IsLimitCommarginal f' f'') :
    IsLimitCommarginal f f'' := by
  obtain ⟨fn, hfn_comm, hfn_lim⟩ := h₁.symm.exists_isCommarginal_tendsto
  obtain ⟨fn'', hfn''_comm, hfn''_lim⟩ := h₂.exists_isCommarginal_tendsto
  exact ⟨fn, fn'', fun n ↦ (hfn_comm n).trans (hfn''_comm n).symm, hfn_lim, hfn''_lim⟩

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522):
homogeneity of limit-commarginality. -/
theorem IsLimitCommarginal.smul {f f' : ℓ^∞(G, ℝ)} (c : ℝ) (h : IsLimitCommarginal f f') :
    IsLimitCommarginal (c • f) (c • f') := by
  obtain ⟨g, g', hcomm, hg, hg'⟩ := h
  exact ⟨fun n ↦ c • g n, fun n ↦ c • g' n, fun n ↦ (hcomm n).smul c,
    hg.const_smul c, hg'.const_smul c⟩

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522):
additivity of limit-commarginality. -/
theorem IsLimitCommarginal.add {f f' g g' : ℓ^∞(G, ℝ)}
    (hf : IsLimitCommarginal f f') (hg : IsLimitCommarginal g g') :
    IsLimitCommarginal (f + g) (f' + g') := by
  obtain ⟨f₁, f₁', hf_comm, hf₁, hf₁'⟩ := hf
  obtain ⟨g₁, g₁', hg_comm, hg₁, hg₁'⟩ := hg
  exact ⟨fun n ↦ f₁ n + g₁ n, fun n ↦ f₁' n + g₁' n, fun n ↦ (hf_comm n).add (hg_comm n),
    hf₁.add hg₁, hf₁'.add hg₁'⟩

theorem IsLimitCommarginal.neg {f f' : ℓ^∞(G, ℝ)} (h : IsLimitCommarginal f f') :
    IsLimitCommarginal (-f) (-f') := by
  simpa using h.smul (-1 : ℝ)

theorem IsLimitCommarginal.sub {f f' g g' : ℓ^∞(G, ℝ)}
    (hf : IsLimitCommarginal f f') (hg : IsLimitCommarginal g g') :
    IsLimitCommarginal (f - g) (f' - g') := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsLimitCommarginal.add_const {f f' : ℓ^∞(G, ℝ)} (c : ℝ) (h : IsLimitCommarginal f f') :
    IsLimitCommarginal (f + const G c) (f' + const G c) :=
  h.add (IsLimitCommarginal.refl (const G c))

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 529–534):
Limit-commarginality is compatible with any upper mean `Mbar`. -/
theorem IsLimitCommarginal.upperMean_eq {f f' : ℓ^∞(G, ℝ)} (h : IsLimitCommarginal f f')
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    Mbar f = Mbar f' := by
  obtain ⟨g, g', hcomm, hg, hg'⟩ := h
  have hMg : Tendsto (fun n : ℕ ↦ Mbar (g n)) atTop (𝓝 (Mbar f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hM.abs_sub_le_norm (g n) f)
      (tendsto_iff_norm_sub_tendsto_zero.mp hg)
  have hMg' : Tendsto (fun n : ℕ ↦ Mbar (g' n)) atTop (𝓝 (Mbar f')) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hM.abs_sub_le_norm (g' n) f')
      (tendsto_iff_norm_sub_tendsto_zero.mp hg')
  have heq : (fun n : ℕ ↦ Mbar (g n)) = fun n : ℕ ↦ Mbar (g' n) := by
    ext n
    exact (hcomm n).upperMean_eq hM
  rw [heq] at hMg
  exact tendsto_nhds_unique hMg hMg'

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522):
Limit-commarginality is compatible with any lower mean `Munder`. -/
theorem IsLimitCommarginal.lowerMean_eq {f f' : ℓ^∞(G, ℝ)} (h : IsLimitCommarginal f f')
    {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) :
    Munder f = Munder f' := by
  have h1 := h.neg.upperMean_eq hM.isUpperMean_conjugate
  simp only [conjugateMean_apply, neg_neg, neg_inj] at h1
  exact h1

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522):
reflexivity of `ℓ¹`-commarginality. -/
theorem IsL1Commarginal.refl (f : ℓ^∞(G, ℝ)) : IsL1Commarginal f f :=
  (IsCommarginal.refl f).isL1Commarginal

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522):
symmetry of `ℓ¹`-commarginality. -/
theorem IsL1Commarginal.symm {f f' : ℓ^∞(G, ℝ)} (h : IsL1Commarginal f f') :
    IsL1Commarginal f' f := by
  obtain ⟨F, h₀, ⟨M, hM⟩, hh₀, hFh₀, h₁, h₂⟩ := h
  refine ⟨fun p ↦ F (p.2, p.1), fun z ↦ h₀ (-z), ⟨M, ?_⟩,
    (Equiv.neg G).summable_iff.mpr hh₀, ?_, h₂, h₁⟩
  · rintro _ ⟨p, rfl⟩
    exact hM ⟨(p.2, p.1), rfl⟩
  · intro x y
    simpa [neg_sub] using hFh₀ y x

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522):
homogeneity of `ℓ¹`-commarginality. -/
theorem IsL1Commarginal.smul {f f' : ℓ^∞(G, ℝ)} (c : ℝ) (h : IsL1Commarginal f f') :
    IsL1Commarginal (c • f) (c • f') := by
  obtain ⟨F, h₀, ⟨M, hM⟩, hh₀, hFh₀, h₁, h₂⟩ := h
  refine ⟨fun p ↦ c * F p, fun z ↦ |c| * h₀ z, ⟨|c| * max M 0, ?_⟩,
    hh₀.mul_left |c|, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hM ⟨p, rfl⟩).trans (le_max_left M 0)) (abs_nonneg c)
  · intro x y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hFh₀ x y) (abs_nonneg c)
  · intro x
    rw [tsum_mul_left, h₁ x]
    rfl
  · intro y
    rw [tsum_mul_left, h₂ y]
    rfl

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522):
additivity of `ℓ¹`-commarginality. -/
theorem IsL1Commarginal.add {f f' g g' : ℓ^∞(G, ℝ)}
    (hf : IsL1Commarginal f f') (hg : IsL1Commarginal g g') :
    IsL1Commarginal (f + g) (f' + g') := by
  obtain ⟨F₁, h₁, ⟨M₁, hM₁⟩, hh₁, hFh₁, h₁₁, h₁₂⟩ := hf
  obtain ⟨F₂, h₂, ⟨M₂, hM₂⟩, hh₂, hFh₂, h₂₁, h₂₂⟩ := hg
  refine ⟨fun p ↦ F₁ p + F₂ p, fun z ↦ h₁ z + h₂ z, ⟨M₁ + M₂, ?_⟩,
    hh₁.add hh₂, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (abs_add_le _ _).trans (add_le_add (hM₁ ⟨p, rfl⟩) (hM₂ ⟨p, rfl⟩))
  · intro x y
    exact (abs_add_le _ _).trans (add_le_add (hFh₁ x y) (hFh₂ x y))
  · intro x
    rw [(summable_snd_of_le_sub hh₁ hFh₁ x).tsum_add (summable_snd_of_le_sub hh₂ hFh₂ x),
      h₁₁ x, h₂₁ x]
    rfl
  · intro y
    rw [(summable_fst_of_le_sub hh₁ hFh₁ y).tsum_add (summable_fst_of_le_sub hh₂ hFh₂ y),
      h₁₂ y, h₂₂ y]
    rfl

theorem IsL1Commarginal.neg {f f' : ℓ^∞(G, ℝ)} (h : IsL1Commarginal f f') :
    IsL1Commarginal (-f) (-f') := by
  simpa using h.smul (-1 : ℝ)

theorem IsL1Commarginal.sub {f f' g g' : ℓ^∞(G, ℝ)}
    (hf : IsL1Commarginal f f') (hg : IsL1Commarginal g g') :
    IsL1Commarginal (f - g) (f' - g') := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsL1Commarginal.add_const {f f' : ℓ^∞(G, ℝ)} (c : ℝ) (h : IsL1Commarginal f f') :
    IsL1Commarginal (f + const G c) (f' + const G c) :=
  h.add (IsL1Commarginal.refl (const G c))

private def shearLeftEquiv (x : G) : G × G ≃ G × G where
  toFun p := (x - p.1, p.1 - p.2)
  invFun q := (x - q.1, x - q.1 - q.2)
  left_inv p := by ext <;> dsimp <;> abel
  right_inv q := by ext <;> dsimp <;> abel

private def shearRightEquiv (z : G) : G × G ≃ G × G where
  toFun p := (p.1 - p.2, p.2 - z)
  invFun q := (q.1 + q.2 + z, q.2 + z)
  left_inv p := by ext <;> dsimp <;> abel
  right_inv q := by ext <;> dsimp <;> abel

/-- Positive-lower-bound step for **Theorem 4.9** (`ℓ¹`-commarginality transitivity,
`banach-ruzsa-v4.tex` line 523). -/
private theorem isL1Commarginal_trans_of_pos {f f' f'' : ℓ^∞(G, ℝ)} {c : ℝ}
    (hc : 0 < c) (hf' : ∀ y : G, c ≤ f' y)
    (h₁ : IsL1Commarginal f f') (h₂ : IsL1Commarginal f' f'') :
    IsL1Commarginal f f'' := by
  obtain ⟨F, h, _, hh, hFh, hF₁, hF₂⟩ := h₁
  obtain ⟨F', h', _, hh', hF'h', hF'₁, hF'₂⟩ := h₂
  have hf'_ne : ∀ y : G, f' y ≠ 0 := fun y ↦ ne_of_gt (hc.trans_le (hf' y))
  have hh_nonneg : ∀ z : G, 0 ≤ h z := fun z ↦ by
    have := (abs_nonneg (F (z, 0))).trans (hFh z 0)
    simpa using this
  have hh'_nonneg : ∀ z : G, 0 ≤ h' z := fun z ↦ by
    have := (abs_nonneg (F' (z, 0))).trans (hF'h' z 0)
    simpa using this
  have hh'_le_tsum : ∀ z : G, h' z ≤ ∑' v : G, h' v :=
    fun z ↦ Summable.le_tsum hh' z (fun u _ ↦ hh'_nonneg u)
  let F'' : G × G → ℝ := fun p ↦ ∑' y : G, F (p.1, y) * F' (y, p.2) / f' y
  let h'' : G → ℝ := fun w ↦ ∑' u : G, h u * h' (w - u) / c
  have hh''_term_sum : ∀ w : G, Summable (fun u : G ↦ h u * h' (w - u) / c) := by
    intro w
    refine Summable.of_nonneg_of_le (fun u ↦ div_nonneg (mul_nonneg (hh_nonneg u)
      (hh'_nonneg (w - u))) hc.le) (fun u ↦ ?_) (hh.mul_right ((∑' v : G, h' v) / c))
    calc
      h u * h' (w - u) / c ≤ h u * (∑' v : G, h' v) / c :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hh'_le_tsum (w - u)) (hh_nonneg u)) hc.le
      _ = h u * ((∑' v : G, h' v) / c) := mul_div_assoc _ _ _
  have hh''_nonneg : ∀ w : G, 0 ≤ h'' w :=
    fun w ↦ tsum_nonneg fun u ↦ div_nonneg (mul_nonneg (hh_nonneg u) (hh'_nonneg (w - u))) hc.le
  have hh''_le : ∀ w : G, h'' w ≤ (∑' u : G, h u) * ((∑' v : G, h' v) / c) := by
    intro w
    calc
      h'' w ≤ ∑' u : G, h u * ((∑' v : G, h' v) / c) := by
        refine (hh''_term_sum w).tsum_le_tsum (fun u ↦ ?_)
          (hh.mul_right ((∑' v : G, h' v) / c))
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hh'_le_tsum (w - u)) (hh_nonneg u)) hc.le
      _ = (∑' u : G, h u) * ((∑' v : G, h' v) / c) := tsum_mul_right
  have hh''_sum : Summable h'' := by
    refine summable_of_sum_le hh''_nonneg (c := (∑' u : G, h u) * (∑' v : G, h' v) / c) fun s ↦ ?_
    dsimp [h'']
    rw [← Summable.tsum_finsetSum (fun w _ ↦ hh''_term_sum w)]
    have hpt : ∀ u : G,
        (∑ w ∈ s, h u * h' (w - u) / c) ≤ (h u / c) * (∑' v : G, h' v) := by
      intro u
      have heq : (∑ w ∈ s, h u * h' (w - u) / c) = (h u / c) * ∑ w ∈ s, h' (w - u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hh_nonneg u) hc.le)
      have hsub_u : Summable (fun w : G ↦ h' (w - u)) := (Equiv.subRight u).summable_iff.mpr hh'
      calc
        (∑ w ∈ s, h' (w - u)) ≤ ∑' w : G, h' (w - u) :=
          Summable.sum_le_tsum s (fun w _ ↦ hh'_nonneg (w - u)) hsub_u
        _ = ∑' v : G, h' v := (Equiv.subRight u).tsum_eq h'
    have hsum_lhs : Summable (fun u : G ↦ ∑ w ∈ s, h u * h' (w - u) / c) :=
      summable_sum fun w _ ↦ hh''_term_sum w
    calc
      (∑' u : G, ∑ w ∈ s, h u * h' (w - u) / c)
          ≤ ∑' u : G, (h u / c) * (∑' v : G, h' v) :=
        hsum_lhs.tsum_le_tsum hpt ((hh.div_const c).mul_right _)
      _ = (∑' u : G, h u) * (∑' v : G, h' v) / c := by
        rw [tsum_mul_right, tsum_div_const, div_mul_eq_mul_div]
  have hterm_le : ∀ x y z : G,
      ‖F (x, y) * F' (y, z) / f' y‖ ≤ h (x - y) * h' (y - z) / c := by
    intro x y z
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hc.trans_le (hf' y))]
    calc
      |F (x, y)| * |F' (y, z)| / f' y ≤ (h (x - y) * h' (y - z)) / f' y :=
        div_le_div_of_nonneg_right
          (mul_le_mul (hFh x y) (hF'h' y z) (abs_nonneg _) (hh_nonneg (x - y)))
          (hc.le.trans (hf' y))
      _ ≤ (h (x - y) * h' (y - z)) / c :=
        div_le_div_of_nonneg_left (mul_nonneg (hh_nonneg (x - y)) (hh'_nonneg (y - z)))
          hc (hf' y)
  have hdom_y_sum : ∀ x z : G, Summable (fun y : G ↦ h (x - y) * h' (y - z) / c) := by
    intro x z
    have heq : (fun y : G ↦ h (x - y) * h' (y - z) / c) =
        (fun u : G ↦ h u * h' ((x - z) - u) / c) ∘ (Equiv.subLeft x) := by
      ext y
      have hsub : y - z = x - z - (x - y) := by abel
      change h (x - y) * h' (y - z) / c = h (x - y) * h' (x - z - (x - y)) / c
      rw [hsub]
    rw [heq]
    exact (Equiv.subLeft x).summable_iff.mpr (hh''_term_sum (x - z))
  have hF''_le_h'' : ∀ x z : G, |F'' (x, z)| ≤ h'' (x - z) := by
    intro x z
    have hdom_y := hdom_y_sum x z
    have habs_y : Summable (fun y : G ↦ ‖F (x, y) * F' (y, z) / f' y‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ hterm_le x y z) hdom_y
    calc
      |F'' (x, z)| ≤ ∑' y : G, ‖F (x, y) * F' (y, z) / f' y‖ :=
        norm_tsum_le_tsum_norm habs_y
      _ ≤ ∑' y : G, h (x - y) * h' (y - z) / c :=
        habs_y.tsum_le_tsum (fun y ↦ hterm_le x y z) hdom_y
      _ = h'' (x - z) := by
        have heq : (fun y : G ↦ h (x - y) * h' (y - z) / c) =
            fun y : G ↦ (fun u : G ↦ h u * h' ((x - z) - u) / c) (Equiv.subLeft x y) := by
          ext y
          have hsub : y - z = x - z - (x - y) := by abel
          change h (x - y) * h' (y - z) / c = h (x - y) * h' (x - z - (x - y)) / c
          rw [hsub]
        rw [heq]
        exact (Equiv.subLeft x).tsum_eq (fun u : G ↦ h u * h' ((x - z) - u) / c)
  have hprod_base : Summable (fun q : G × G ↦ (h q.1 / c) * h' q.2) :=
    (hh.div_const c).mul_of_nonneg hh' (fun u ↦ div_nonneg (hh_nonneg u) hc.le) hh'_nonneg
  refine ⟨F'', h'', ⟨(∑' u : G, h u) * ((∑' v : G, h' v) / c), ?_⟩,
    hh''_sum, hF''_le_h'', ?_, ?_⟩
  · rintro _ ⟨⟨x, z⟩, rfl⟩
    exact (hF''_le_h'' x z).trans (hh''_le (x - z))
  · intro x
    have hprod_x :
        Summable (Function.uncurry fun y z : G ↦ F (x, y) * F' (y, z) / f' y) := by
      have hdom : Summable (fun p : G × G ↦ h (x - p.1) * h' (p.1 - p.2) / c) := by
        have heq : (fun p : G × G ↦ h (x - p.1) * h' (p.1 - p.2) / c) =
            (fun q : G × G ↦ (h q.1 / c) * h' q.2) ∘ (shearLeftEquiv x) := by
          ext p
          dsimp [shearLeftEquiv]
          ring
        rw [heq]
        exact (shearLeftEquiv x).summable_iff.mpr hprod_base
      exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ hterm_le x p.1 p.2) hdom)
    have hcomm :
        (∑' y : G, ∑' z : G, F (x, y) * F' (y, z) / f' y) =
          ∑' z : G, ∑' y : G, F (x, y) * F' (y, z) / f' y :=
      (hprod_x.tsum_comm'
        (fun y ↦ by
          have heq : (fun z : G ↦ F (x, y) * F' (y, z) / f' y) =
              fun z : G ↦ (F (x, y) / f' y) * F' (y, z) := by ext z; ring
          rw [heq]
          exact (summable_snd_of_le_sub hh' hF'h' y).mul_left _)
        (fun z ↦ Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun y ↦ hterm_le x y z) (hdom_y_sum x z)))).symm
    change (∑' z : G, ∑' y : G, F (x, y) * F' (y, z) / f' y) = f x
    rw [← hcomm]
    have hinner : ∀ y : G,
        (∑' z : G, F (x, y) * F' (y, z) / f' y) = F (x, y) := by
      intro y
      have heq : (fun z : G ↦ F (x, y) * F' (y, z) / f' y) =
          fun z : G ↦ (F (x, y) / f' y) * F' (y, z) := by ext z; ring
      rw [heq, tsum_mul_left, hF'₁ y, div_mul_cancel₀ _ (hf'_ne y)]
    simp_rw [hinner, hF₁ x]
  · intro z
    have hprod_z :
        Summable (Function.uncurry fun x y : G ↦ F (x, y) * F' (y, z) / f' y) := by
      have hdom : Summable (fun p : G × G ↦ h (p.1 - p.2) * h' (p.2 - z) / c) := by
        have heq : (fun p : G × G ↦ h (p.1 - p.2) * h' (p.2 - z) / c) =
            (fun q : G × G ↦ (h q.1 / c) * h' q.2) ∘ (shearRightEquiv z) := by
          ext p
          dsimp [shearRightEquiv]
          ring
        rw [heq]
        exact (shearRightEquiv z).summable_iff.mpr hprod_base
      exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ hterm_le p.1 p.2 z) hdom)
    have hcomm :
        (∑' x : G, ∑' y : G, F (x, y) * F' (y, z) / f' y) =
          ∑' y : G, ∑' x : G, F (x, y) * F' (y, z) / f' y :=
      (hprod_z.tsum_comm'
        (fun x ↦ Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun y ↦ hterm_le x y z) (hdom_y_sum x z)))
        (fun y ↦ by
          have heq : (fun x : G ↦ F (x, y) * F' (y, z) / f' y) =
              fun x : G ↦ F (x, y) * (F' (y, z) / f' y) := by ext x; ring
          rw [heq]
          exact (summable_fst_of_le_sub hh hFh y).mul_right _)).symm
    change (∑' x : G, ∑' y : G, F (x, y) * F' (y, z) / f' y) = f'' z
    rw [hcomm]
    have hinner : ∀ y : G,
        (∑' x : G, F (x, y) * F' (y, z) / f' y) = F' (y, z) := by
      intro y
      have heq : (fun x : G ↦ F (x, y) * F' (y, z) / f' y) =
          fun x : G ↦ F (x, y) * (F' (y, z) / f' y) := by ext x; ring
      rw [heq, tsum_mul_right, hF₂ y, mul_div_cancel₀ _ (hf'_ne y)]
    simp_rw [hinner, hF'₂ z]

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–523):
transitivity of `ℓ¹`-commarginality. -/
theorem IsL1Commarginal.trans {f f' f'' : ℓ^∞(G, ℝ)}
    (h₁ : IsL1Commarginal f f') (h₂ : IsL1Commarginal f' f'') :
    IsL1Commarginal f f'' := by
  let C : ℝ := ‖f'‖ + 1
  have hpos : ∀ y : G, (1 : ℝ) ≤ (f' + const G C) y := fun y ↦ by
    have hy := neg_norm_le_apply f' y
    simp only [lp.coeFn_add, Pi.add_apply, const_apply, C]
    linarith
  have h12 := isL1Commarginal_trans_of_pos one_pos hpos (h₁.add_const C) (h₂.add_const C)
  have hsub := h12.add_const (-C)
  have hf : (f + const G C) + const G (-C) = f := by ext x; simp
  have hf'' : (f'' + const G C) + const G (-C) = f'' := by ext x; simp
  rwa [hf, hf''] at hsub

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522, 535):
`ℓ¹`-commarginality is compatible with any upper mean `Mbar`. -/
theorem IsL1Commarginal.upperMean_eq {f f' : ℓ^∞(G, ℝ)} (h : IsL1Commarginal f f')
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    Mbar f = Mbar f' :=
  h.isLimitCommarginal.upperMean_eq hM

/-- **Theorem 4.9** (`\label{limcomm}`, `banach-ruzsa-v4.tex` lines 519–522, 535):
`ℓ¹`-commarginality is compatible with any lower mean `Munder`. -/
theorem IsL1Commarginal.lowerMean_eq {f f' : ℓ^∞(G, ℝ)} (h : IsL1Commarginal f f')
    {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) :
    Munder f = Munder f' :=
  h.isLimitCommarginal.lowerMean_eq hM

end Papers.arxiv_2511_18064
