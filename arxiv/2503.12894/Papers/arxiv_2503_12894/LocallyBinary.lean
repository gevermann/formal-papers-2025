module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894 (v1),
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12894.FunctionBounds

/-!
# $b$-Symbol Locally Binary Functions (`arXiv:2503.12894v1`, Section 5)

This module formalizes Section 5 of Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi,
*"Function-Correcting Codes for $b$-Symbol Read Channels"* (`arXiv:2503.12894v1`), inside
`namespace Papers.«arxiv-2503.12894»`:

## Main declarations

* `funcBSymbolBall` and `mem_funcBSymbolBall`: the $b$-symbol function ball
  `B_b^f(x, ρ) = {f(x') : d_b(x, x') ≤ ρ}` around `x : Fin k → F` (Sec. 5, Def. 5.1), together
  with center membership, nonemptiness, radius monotonicity, and bridge to `TauCeti.bSymbolBall`.
* `IsLocallyBinaryBSymbol`, `isLocallyBinaryBSymbol_def`, and `isLocallyBinaryBSymbol_iff`:
  `ρ`-$b$-locally binary functions satisfying `(funcBSymbolBall f b x ρ).card ≤ 2` for every
  `x : Fin k → F` (Sec. 5, Def. 5.2), plus two-value codomain instances and the two-point ball
  identification `funcBSymbolBall_eq_pair_of_isLocallyBinaryBSymbol`.
* `locallyBinaryBit`, `locallyBinaryEncoder`, `isBSymbolFCC_locallyBinaryEncoder`,
  `lemma_5_1_upper`, `lemma_5_1`, and `lemma_5_1_counterexample_const`: explicit
  `(2 * t - b + 1)`-fold repetition construction over arbitrary `[DecidableEq Y]` codomains, the
  optimal redundancy sandwich `2 * (t - b + 1) ≤ optimalBSymbolFCCRedundancy f b t ≤ 2 * t - b + 1`
  for non-constant `2 * t`-$b$-locally binary functions with `b - 1 < t` (Sec. 5, Lemma 5.1), the
  constant-function counterexample when `(Set.range f).Nontrivial` is omitted, the `b = 1`
  exact-redundancy specialization, and a concrete `Fin 4 → ZMod 2` witness.
-/

public section

namespace Papers.arxiv_2503_12894

open Finset

/-! ### 1. Function Balls in the $b$-Symbol Metric (Section 5, Definition 5.1) -/

section FunctionBalls

/-- **Section 5, Definition 5.1**: Function ball `B_b^f(x, ρ)` of `f : (Fin k → F) → Y` with
$b$-symbol radius `ρ` around `x : Fin k → F`. -/
def funcBSymbolBall {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y] {k : ℕ}
    (f : (Fin k → F) → Y) (b : ℕ) (x : Fin k → F) (ρ : ℕ) : Finset Y :=
  (Finset.univ.filter fun x' : Fin k → F ↦ TauCeti.bSymbolDist b x x' ≤ ρ).image f

theorem funcBSymbolBall_def {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y] {k : ℕ}
    (f : (Fin k → F) → Y) (b : ℕ) (x : Fin k → F) (ρ : ℕ) :
    funcBSymbolBall f b x ρ =
      (Finset.univ.filter fun x' : Fin k → F ↦ TauCeti.bSymbolDist b x x' ≤ ρ).image f := by
  simp [funcBSymbolBall]

@[simp, grind =]
theorem mem_funcBSymbolBall {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y] {k : ℕ}
    (f : (Fin k → F) → Y) (b : ℕ) (x : Fin k → F) (ρ : ℕ) (y : Y) :
    y ∈ funcBSymbolBall f b x ρ ↔
      ∃ x' : Fin k → F, TauCeti.bSymbolDist b x x' ≤ ρ ∧ f x' = y := by
  simp [funcBSymbolBall]

/-- `funcBSymbolBall f b x ρ` equals the image of `TauCeti.bSymbolBall b x ρ` under `f`. -/
theorem funcBSymbolBall_eq_image_bSymbolBall {F Y : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq Y] {k : ℕ} (f : (Fin k → F) → Y) (b : ℕ) (x : Fin k → F) (ρ : ℕ) :
    funcBSymbolBall f b x ρ = (TauCeti.bSymbolBall b x ρ).image f := by
  ext y
  simp [TauCeti.mem_bSymbolBall]

/-- The center value `f x` always lies in `funcBSymbolBall f b x ρ`. -/
theorem apply_mem_funcBSymbolBall {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y]
    {k : ℕ} (f : (Fin k → F) → Y) (b : ℕ) (x : Fin k → F) (ρ : ℕ) :
    f x ∈ funcBSymbolBall f b x ρ :=
  (mem_funcBSymbolBall f b x ρ (f x)).mpr ⟨x, by simp, rfl⟩

/-- Every function $b$-symbol ball is nonempty. -/
theorem funcBSymbolBall_nonempty {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y]
    {k : ℕ} (f : (Fin k → F) → Y) (b : ℕ) (x : Fin k → F) (ρ : ℕ) :
    (funcBSymbolBall f b x ρ).Nonempty :=
  ⟨f x, apply_mem_funcBSymbolBall f b x ρ⟩

/-- Monotonicity of `funcBSymbolBall` in the radius `ρ`. -/
theorem funcBSymbolBall_mono {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y]
    {k : ℕ} (f : (Fin k → F) → Y) (b : ℕ) (x : Fin k → F) {ρ₁ ρ₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) :
    funcBSymbolBall f b x ρ₁ ⊆ funcBSymbolBall f b x ρ₂ := by
  intro y hy
  rcases (mem_funcBSymbolBall f b x ρ₁ y).mp hy with ⟨x', hx', rfl⟩
  exact (mem_funcBSymbolBall f b x ρ₂ (f x')).mpr ⟨x', hx'.trans hρ, rfl⟩

/-- At radius `0` (for `1 ≤ b`), the function ball around `x` is the singleton `{f x}`. -/
@[simp]
theorem funcBSymbolBall_zero {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y]
    {k b : ℕ} (hb : 1 ≤ b) (f : (Fin k → F) → Y) (x : Fin k → F) :
    funcBSymbolBall f b x 0 = {f x} := by
  ext y
  simp only [mem_funcBSymbolBall, Nat.le_zero, TauCeti.bSymbolDist_eq_zero_iff hb,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, h, hy⟩ ↦ hy.symm.trans (congrArg f h.symm), fun hy ↦ ⟨x, rfl, hy.symm⟩⟩

end FunctionBalls

/-! ### 2. $\rho$-$b$-Locally Binary Functions (Section 5, Definition 5.2) -/

section LocallyBinaryDefs

/-- **Section 5, Definition 5.2**: A function `f : (Fin k → F) → Y` is `ρ`-$b$-locally binary iff
every radius-`ρ` function $b$-symbol ball has cardinality at most `2`. -/
def IsLocallyBinaryBSymbol {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y] {k : ℕ}
    (f : (Fin k → F) → Y) (b ρ : ℕ) : Prop :=
  ∀ x : Fin k → F, (funcBSymbolBall f b x ρ).card ≤ 2

theorem isLocallyBinaryBSymbol_def {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y]
    {k : ℕ} (f : (Fin k → F) → Y) (b ρ : ℕ) :
    IsLocallyBinaryBSymbol f b ρ = ∀ x : Fin k → F, (funcBSymbolBall f b x ρ).card ≤ 2 := by
  simp [IsLocallyBinaryBSymbol]

@[simp, grind =]
theorem isLocallyBinaryBSymbol_iff {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y]
    {k : ℕ} (f : (Fin k → F) → Y) (b ρ : ℕ) :
    IsLocallyBinaryBSymbol f b ρ ↔ ∀ x : Fin k → F, (funcBSymbolBall f b x ρ).card ≤ 2 :=
  Iff.rfl

/-- Decreasing the radius preserves `IsLocallyBinaryBSymbol`. -/
theorem IsLocallyBinaryBSymbol.anti {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y]
    {k : ℕ} {f : (Fin k → F) → Y} {b ρ₁ ρ₂ : ℕ} (hρ : ρ₁ ≤ ρ₂)
    (hlb : IsLocallyBinaryBSymbol f b ρ₂) :
    IsLocallyBinaryBSymbol f b ρ₁ :=
  fun x ↦ (Finset.card_le_card (funcBSymbolBall_mono f b x hρ)).trans (hlb x)

/-- Every function into a codomain of size at most `2` is `ρ`-$b$-locally binary for all `ρ`. -/
theorem isLocallyBinaryBSymbol_of_card_le_two {F Y : Type*} [Fintype F] [DecidableEq F]
    [Fintype Y] [DecidableEq Y] {k : ℕ} (f : (Fin k → F) → Y) (b ρ : ℕ)
    (hY : Fintype.card Y ≤ 2) :
    IsLocallyBinaryBSymbol f b ρ :=
  fun x ↦ (Finset.card_le_univ (funcBSymbolBall f b x ρ)).trans hY

/-- When `f` is `ρ`-$b$-locally binary and `x, x'` lie within $b$-symbol distance `ρ` with
`f x ≠ f x'`, both function balls `B_b^f(x, ρ)` and `B_b^f(x', ρ)` equal `{f x, f x'}`. -/
theorem funcBSymbolBall_eq_pair_of_isLocallyBinaryBSymbol {F Y : Type*} [Fintype F]
    [DecidableEq F] [DecidableEq Y] {k b ρ : ℕ} {f : (Fin k → F) → Y}
    (hlb : IsLocallyBinaryBSymbol f b ρ) {x x' : Fin k → F}
    (hd : TauCeti.bSymbolDist b x x' ≤ ρ) (hne : f x ≠ f x') :
    funcBSymbolBall f b x ρ = {f x, f x'} ∧ funcBSymbolBall f b x' ρ = {f x, f x'} := by
  have hcard_pair : ({f x, f x'} : Finset Y).card = 2 := Finset.card_pair hne
  have hsub₁ : ({f x, f x'} : Finset Y) ⊆ funcBSymbolBall f b x ρ := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact apply_mem_funcBSymbolBall f b x ρ
    · rw [Finset.mem_singleton.mp hy']
      exact (mem_funcBSymbolBall f b x ρ (f x')).mpr ⟨x', hd, rfl⟩
  have hsub₂ : ({f x, f x'} : Finset Y) ⊆ funcBSymbolBall f b x' ρ := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (mem_funcBSymbolBall f b x' ρ (f x)).mpr
        ⟨x, (TauCeti.bSymbolDist_comm b x' x).trans_le hd, rfl⟩
    · rw [Finset.mem_singleton.mp hy']
      exact apply_mem_funcBSymbolBall f b x' ρ
  exact ⟨(Finset.eq_of_subset_of_card_le hsub₁ ((hlb x).trans_eq hcard_pair.symm)).symm,
    (Finset.eq_of_subset_of_card_le hsub₂ ((hlb x').trans_eq hcard_pair.symm)).symm⟩

end LocallyBinaryDefs

/-! ### 3. Optimal Redundancy Bounds for $2t$-$b$-Locally Binary Functions (Lemma 5.1) -/

section Lemma51

private noncomputable def valRank {F Y : Type*} [Fintype F] [DecidableEq Y] {k : ℕ}
    (f : (Fin k → F) → Y) (y : Y) : ℕ :=
  if hy : y ∈ (Finset.univ : Finset (Fin k → F)).image f then
    ((Finset.univ.image f).equivFin ⟨y, hy⟩).1
  else 0

private theorem valRank_injective_on_range {F Y : Type*} [Fintype F] [DecidableEq Y] {k : ℕ}
    (f : (Fin k → F) → Y) {x x' : Fin k → F} (h : valRank f (f x) = valRank f (f x')) :
    f x = f x' := by
  have hx : f x ∈ (Finset.univ : Finset (Fin k → F)).image f :=
    Finset.mem_image_of_mem f (Finset.mem_univ x)
  have hx' : f x' ∈ (Finset.univ : Finset (Fin k → F)).image f :=
    Finset.mem_image_of_mem f (Finset.mem_univ x')
  simp only [valRank, hx, hx', ↓reduceDIte] at h
  have heq := ((Finset.univ.image f).equivFin).injective (Fin.ext h)
  exact congrArg Subtype.val heq

/-- Redundancy symbol `p(x)` of Section 5, Lemma 5.1: equips the finite image of `f` with a finite
linear order (requiring only `[DecidableEq Y]`) and returns `a₁` when `f x` attains the maximum
rank on `funcBSymbolBall f b x ρ`, and `a₀` otherwise. -/
noncomputable def locallyBinaryBit {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y]
    {k : ℕ} (f : (Fin k → F) → Y) (b ρ : ℕ) (a₀ a₁ : F) (x : Fin k → F) : F :=
  if valRank f (f x) =
      ((funcBSymbolBall f b x ρ).image (valRank f)).max'
        ((funcBSymbolBall_nonempty f b x ρ).image (valRank f))
  then a₁ else a₀

/-- Explicit systematic FCBC encoder `x ↦ (x, p(x)^{2t - b + 1})` of Section 5, Lemma 5.1. -/
noncomputable def locallyBinaryEncoder {F Y : Type*} [Fintype F] [DecidableEq F] [DecidableEq Y]
    {k : ℕ} (f : (Fin k → F) → Y) (b t : ℕ) (a₀ a₁ : F) :
    (Fin k → F) → (Fin (k + (2 * t - b + 1)) → F) :=
  TauCeti.mkSystematicEncoder fun x _ ↦ locallyBinaryBit f b (2 * t) a₀ a₁ x

theorem locallyBinaryBit_ne_of_bSymbolDist_le {F Y : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq Y] {k b ρ : ℕ} {f : (Fin k → F) → Y} (hlb : IsLocallyBinaryBSymbol f b ρ)
    {a₀ a₁ : F} (ha : a₀ ≠ a₁) {x x' : Fin k → F}
    (hd : TauCeti.bSymbolDist b x x' ≤ ρ) (hne : f x ≠ f x') :
    locallyBinaryBit f b ρ a₀ a₁ x ≠ locallyBinaryBit f b ρ a₀ a₁ x' := by
  have hr_ne : valRank f (f x) ≠ valRank f (f x') :=
    fun h ↦ hne (valRank_injective_on_range f h)
  obtain ⟨hB₁, hB₂⟩ := funcBSymbolBall_eq_pair_of_isLocallyBinaryBSymbol hlb hd hne
  have hmax_eq :
      ((funcBSymbolBall f b x ρ).image (valRank f)).max'
        ((funcBSymbolBall_nonempty f b x ρ).image (valRank f)) =
      ((funcBSymbolBall f b x' ρ).image (valRank f)).max'
        ((funcBSymbolBall_nonempty f b x' ρ).image (valRank f)) := by
    simp only [hB₁, hB₂]
  let m := ((funcBSymbolBall f b x ρ).image (valRank f)).max'
    ((funcBSymbolBall_nonempty f b x ρ).image (valRank f))
  have hm_mem : m ∈ ({valRank f (f x), valRank f (f x')} : Finset ℕ) := by
    have hmem := Finset.max'_mem ((funcBSymbolBall f b x ρ).image (valRank f))
      ((funcBSymbolBall_nonempty f b x ρ).image (valRank f))
    change m ∈ _ at hmem
    rw [hB₁, Finset.image_insert, Finset.image_singleton] at hmem
    exact hmem
  dsimp only [locallyBinaryBit]
  rw [← hmax_eq]
  change (if valRank f (f x) = m then a₁ else a₀) ≠ (if valRank f (f x') = m then a₁ else a₀)
  rcases Finset.mem_insert.mp hm_mem with hfx | hfx'
  · rw [hfx]
    simp only [↓reduceIte, hr_ne.symm]
    exact ha.symm
  · rw [Finset.mem_singleton.mp hfx']
    simp only [hr_ne, ↓reduceIte]
    exact ha

/-- The `(2 * t - b + 1)`-repetition encoder `locallyBinaryEncoder` is a valid `(f, b, t)`-FCBC
whenever `f` is `2 * t`-$b$-locally binary (`a₀ ≠ a₁`, `1 ≤ b ≤ k`, `b - 1 < t`). -/
theorem isBSymbolFCC_locallyBinaryEncoder {F Y : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq Y] {k b t : ℕ} {a₀ a₁ : F} (ha : a₀ ≠ a₁)
    (hb : 1 ≤ b) (hbk : b ≤ k) (ht : b - 1 < t)
    {f : (Fin k → F) → Y} (hlb : IsLocallyBinaryBSymbol f b (2 * t)) :
    IsBSymbolFCC f b t (locallyBinaryEncoder f b t a₀ a₁) := by
  rw [isBSymbolFCC_iff]
  refine ⟨TauCeti.isSystematicEncoder_mkSystematicEncoder _, fun x x' hne ↦ ?_⟩
  let r := 2 * t - b + 1
  have hbr : b - 1 ≤ r := by omega
  by_cases hbit :
      locallyBinaryBit f b (2 * t) a₀ a₁ x = locallyBinaryBit f b (2 * t) a₀ a₁ x'
  · -- Case 1: identical redundancy bits force `2 * t < bSymbolDist b x x'`
    have hd_gt : 2 * t + 1 ≤ TauCeti.bSymbolDist b x x' := by
      by_contra hlt
      exact locallyBinaryBit_ne_of_bSymbolDist_le hlb ha (by omega) hne hbit
    have hmon := bSymbolDist_le_append_same_right hb hbk hbr x x'
      (fun _ : Fin r ↦ locallyBinaryBit f b (2 * t) a₀ a₁ x)
    dsimp only [locallyBinaryEncoder]
    rw [TauCeti.mkSystematicEncoder_def, TauCeti.mkSystematicEncoder_def, ← hbit]
    exact hd_gt.trans hmon
  · -- Case 2: distinct redundancy bits contribute `r = 2 * t - b + 1` Hamming mismatches
    have hx_ne : x ≠ x' := fun h ↦ hne (congrArg f h)
    have hham_x : 1 ≤ hammingDist x x' := hammingDist_pos.mpr hx_ne
    have hsys := TauCeti.isSystematicEncoder_mkSystematicEncoder
      (fun u (_ : Fin r) ↦ locallyBinaryBit f b (2 * t) a₀ a₁ u)
    have hham_split := TauCeti.IsSystematicEncoder.hammingDist_eq hsys x x'
    rw [TauCeti.redundancyPart_mkSystematicEncoder] at hham_split
    have hham_red :
        hammingDist (fun _ : Fin r ↦ locallyBinaryBit f b (2 * t) a₀ a₁ x)
          (fun _ : Fin r ↦ locallyBinaryBit f b (2 * t) a₀ a₁ x') = r := by
      rw [hammingDist]
      have huniv :
          (Finset.univ.filter fun j : Fin r ↦
            locallyBinaryBit f b (2 * t) a₀ a₁ x ≠
              locallyBinaryBit f b (2 * t) a₀ a₁ x') = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    let enc := locallyBinaryEncoder f b t a₀ a₁
    have hham_enc : r + 1 ≤ hammingDist (enc x) (enc x') := by
      change r + 1 ≤ hammingDist
        (TauCeti.mkSystematicEncoder (fun u _ ↦ locallyBinaryBit f b (2 * t) a₀ a₁ u) x)
        (TauCeti.mkSystematicEncoder (fun u _ ↦ locallyBinaryBit f b (2 * t) a₀ a₁ u) x')
      rw [hham_split, hham_red]
      omega
    have hb_kr : b ≤ k + r := by omega
    by_cases hhigh : (k + r) - b + 1 < hammingDist (enc x) (enc x')
    · have hfull := (lemma_2_1 hb hb_kr (enc x) (enc x')).2.1 hhigh
      change 2 * t + 1 ≤ TauCeti.bSymbolDist b (enc x) (enc x')
      omega
    · have hlow := (lemma_2_1 hb hb_kr (enc x) (enc x')).1
        (by omega) (by omega)
      change 2 * t + 1 ≤ TauCeti.bSymbolDist b (enc x) (enc x')
      omega

/-- **Section 5, Lemma 5.1 (Unconditional Upper Bound)**: For any `2 * t`-$b$-locally binary
function `f : (Fin k → F) → Y` (including constant functions) over a nontrivial finite alphabet `F`
with `1 ≤ b ≤ k` and `b - 1 < t`, `optimalBSymbolFCCRedundancy f b t ≤ 2 * t - b + 1`. -/
theorem lemma_5_1_upper {F Y : Type*} [Fintype F] [DecidableEq F] (hF : Nontrivial F)
    [DecidableEq Y] {k b t : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (ht : b - 1 < t)
    (f : (Fin k → F) → Y) (hlb : IsLocallyBinaryBSymbol f b (2 * t)) :
    optimalBSymbolFCCRedundancy f b t ≤ 2 * t - b + 1 := by
  obtain ⟨a₀, a₁, ha⟩ := hF
  exact optimalBSymbolFCCRedundancy_le (isBSymbolFCC_locallyBinaryEncoder ha hb hbk ht hlb)

/-- **Section 5, Lemma 5.1**: For any non-constant `2 * t`-$b$-locally binary function
`f : (Fin k → F) → Y` over a nontrivial finite alphabet `F` with `1 ≤ b ≤ k` and `b - 1 < t`, the
optimal FCBC redundancy satisfies `2 * (t - b + 1) ≤ r_b^f(k, t) ≤ 2 * t - b + 1`. -/
theorem lemma_5_1 {F Y : Type*} [Fintype F] [DecidableEq F] (hF : Nontrivial F)
    [DecidableEq Y] {k b t : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (ht : b - 1 < t)
    (f : (Fin k → F) → Y) (hf_nt : (Set.range f).Nontrivial)
    (hlb : IsLocallyBinaryBSymbol f b (2 * t)) :
    2 * (t - b + 1) ≤ optimalBSymbolFCCRedundancy f b t ∧
      optimalBSymbolFCCRedundancy f b t ≤ 2 * t - b + 1 :=
  ⟨corollary_3_3_part2 hF hb hbk f hf_nt ht, lemma_5_1_upper hF hb hbk ht f hlb⟩

/-- **Counterexample showing `(Set.range f).Nontrivial` (`|Im(f)| ≥ 2`) is required for the lower
bound in Lemma 5.1**: Over `ZMod 2` (`q = 2`) with `b = 3`, `k = 4`, and `t = 3` (`2 < 3 < 4` and
`t = 3 > ⌊(3 - 1) / 2⌋ = 1`), the constant zero function `f : (Fin 4 → ZMod 2) → ZMod 2` is
`6`-$3$-locally binary (`|B_3^f(x, 6)| = 1 ≤ 2`), yet `r_3^f(4, 3) = 0 < 2 * (3 - 3 + 1) = 2`. -/
theorem lemma_5_1_counterexample_const :
    let f : (Fin 4 → ZMod 2) → ZMod 2 := fun _ ↦ 0
    2 < 3 ∧ 3 < 4 ∧ (3 - 1) / 2 < 3 ∧
      IsLocallyBinaryBSymbol f 3 (2 * 3) ∧
      optimalBSymbolFCCRedundancy f 3 3 = 0 ∧
      ¬ (2 * (3 - 3 + 1) ≤ optimalBSymbolFCCRedundancy f 3 3) := by
  intro f
  have hlb : IsLocallyBinaryBSymbol f 3 (2 * 3) := by
    intro x
    have hsub : funcBSymbolBall f 3 x 6 ⊆ {0} := by
      intro y hy
      obtain ⟨_, _, rfl⟩ := (mem_funcBSymbolBall f 3 x 6 y).mp hy
      simp [f]
    exact (Finset.card_le_card hsub).trans (by decide)
  have hsub : (Set.range f).Subsingleton := by
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; rfl
  have hz : optimalBSymbolFCCRedundancy f 3 3 = 0 :=
    optimalBSymbolFCCRedundancy_eq_zero_of_subsingleton_range hsub 3 3
  exact ⟨by decide, by decide, by decide, hlb, hz, by omega⟩

/-- At `b = 1` (the Hamming channel), the upper and lower bounds in `lemma_5_1` coincide,
giving `optimalBSymbolFCCRedundancy f 1 t = 2 * t` for every non-constant `2 * t`-$1$-locally
binary function with `1 ≤ k` and `1 ≤ t`. -/
theorem optimalBSymbolFCCRedundancy_one_eq_two_mul_of_locallyBinary {F Y : Type*}
    [Fintype F] [DecidableEq F] (hF : Nontrivial F) [DecidableEq Y] {k t : ℕ}
    (hk : 1 ≤ k) (ht1 : 1 ≤ t) (f : (Fin k → F) → Y)
    (hf_nt : (Set.range f).Nontrivial) (hlb : IsLocallyBinaryBSymbol f 1 (2 * t)) :
    optimalBSymbolFCCRedundancy f 1 t = 2 * t := by
  have h := lemma_5_1 hF le_rfl hk (by omega) f hf_nt hlb
  omega

/-! ### 4. Concrete Non-Vacuity Verification on `Fin 4 → ZMod 2` -/

/-- The 4-bit boolean OR function `x₀ ∨ x₁ ∨ x₂ ∨ x₃` on `Fin 4 → ZMod 2` (featured in
Figure 2 of `arXiv:2503.12894v1`) satisfies all hypotheses of `lemma_5_1` at `b = 3, t = 3`,
yielding `2 ≤ r_3^f(4, 3) ≤ 4`. -/
theorem lemma_5_1_binary_or_four :
    let f : (Fin 4 → ZMod 2) → Bool := fun x ↦ decide (∃ i : Fin 4, x i ≠ 0)
    IsLocallyBinaryBSymbol f 3 6 ∧
      2 ≤ optimalBSymbolFCCRedundancy f 3 3 ∧
      optimalBSymbolFCCRedundancy f 3 3 ≤ 4 := by
  intro f
  have hlb : IsLocallyBinaryBSymbol f 3 6 :=
    isLocallyBinaryBSymbol_of_card_le_two f 3 6 (by decide)
  have hf_nt : (Set.range f).Nontrivial := by
    refine ⟨false, ⟨0, by decide⟩, true, ⟨fun _ ↦ 1, by decide⟩, by decide⟩
  have hbounds := lemma_5_1 (inferInstance : Nontrivial (ZMod 2))
    (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) (by decide : 3 - 1 < 3)
    f hf_nt hlb
  exact ⟨hlb, hbounds.1, hbounds.2⟩

end Lemma51

end Papers.arxiv_2503_12894
