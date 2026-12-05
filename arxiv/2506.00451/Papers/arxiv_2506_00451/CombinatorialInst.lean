module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuhui Zhang, Jian Zhou, "A Formula for
   Connected Bosonic \(n\)-Point Functions for the BKP Hierarchy", arXiv:2506.00451 (v1),
   https://arxiv.org/abs/2506.00451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_00451.CombinatorialLemma

/-!
# Ordered Laurent Series Expansions and Instantiation of Lemma GEQ

This module proves the ordered multivariable formal Laurent series identities in `LSeries K n`
(`HahnSeries (Lex (Fin n →₀ ℤ)) K`) for rational kernels of the form $\frac{a_j}{b_i + a_j}$ and
$\frac{b_i - a_j}{b_i + a_j}$, defines the BKP formal series $s_0(w, z)$ and $t_0(z)$, and
instantiates the abstract combinatorial identity `lemma_GEQ_abstract` in `LSeries K n` to obtain
`lemma_GNCi`, `lemma_GEQ`, and the signed BKP cycle specialization at $x_i = -y_i = z_i$.

## Main declarations

* `Papers.«arxiv-2506.00451».smul_zVar_add_smul_zVar_ne_zero`,
  `Papers.«arxiv-2506.00451».invAddQuot_comm_of_ne`,
  `Papers.«arxiv-2506.00451».offDiagCompat_neg_invAddQuot_of_injective`:
  non-vanishing of $u z_i + v z_j$ for $i \neq j$ and off-diagonal skew-compatibility of
  $-x / (y + x)$ on `LSeries K n`.
* `Papers.«arxiv-2506.00451».invAddQuotSeriesLt`,
  `Papers.«arxiv-2506.00451».invAddQuotSeriesGt`,
  `Papers.«arxiv-2506.00451».invAddQuot_smul_zVar_of_lt`,
  `Papers.«arxiv-2506.00451».invAddQuot_smul_zVar_of_gt`,
  `Papers.«arxiv-2506.00451».invAddDiffQuot`:
  explicit geometric-series expansions for $\frac{v z_j}{u z_i + v z_j}$, $\frac{z_j}{z_i - z_j}$,
  $\frac{z_i + z_j}{z_i - z_j}$, and $\frac{y_i - x_j}{y_i + x_j}$, and relation to `altTailBKP`.
* `Papers.«arxiv-2506.00451».s0BKP`, `Papers.«arxiv-2506.00451».sBKP`,
  `Papers.«arxiv-2506.00451».t0BKP`, `Papers.«arxiv-2506.00451».coeff_s0BKP_smul_zVar`,
  `Papers.«arxiv-2506.00451».coeff_t0BKP_smul_zVar`:
  formal BKP series $s_0(w, z)$, $s(w, z) = s_0(-w, z)$, and $t_0(z)$ in `LSeries K n`.
* `Papers.«arxiv-2506.00451».lemma_GNCi`, `Papers.«arxiv-2506.00451».lemma_GEQ`,
  `Papers.«arxiv-2506.00451».lemma_GEQ_zVar`, `Papers.«arxiv-2506.00451».lemma_GEQ_bkp`:
  concrete `LSeries K n` versions of `Lemma \ref{GEQ}` / `\eqref{GNCi}` and specialization at
  $x_i = z_i, y_i = -z_i$.

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Section 1
  (`\eqref{GNCi}`, lines 238--256) and Section 4 (`\eqref{st}` and `Lemma \ref{GEQ}`,
  lines 598--690).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open HahnSeries Equiv

/-! ### Off-Diagonal Compatibility of `invAddQuot` on `LSeries K n` -/

section OffDiagCompatLSeries

/-- Scalar multiple `u • zVar K n i` as a single Hahn-series monomial. -/
lemma smul_zVar_eq_single (K : Type*) [CommRing K] (n : ℕ) (i : Fin n) (u : K) :
    u • zVar K n i = HahnSeries.single (toLex (Finsupp.single i (-1 : ℤ))) u := by
  ext g
  rw [zVar_def, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  split_ifs <;> simp

/-- For distinct coordinates `i ≠ j` and units `u, v : Kˣ`, `u • z_i + v • z_j ≠ 0` in
`LSeries K n`. -/
lemma smul_zVar_add_smul_zVar_ne_zero (K : Type*) [Field K] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (u v : Kˣ) :
    (u : K) • zVar K n i + (v : K) • zVar K n j ≠ 0 := by
  intro hzero
  have hc := congrArg (fun f : LSeries K n ↦ f.coeff (toLex (Finsupp.single i (-1 : ℤ)))) hzero
  have hne_exp : toLex (Finsupp.single i (-1 : ℤ)) ≠ toLex (Finsupp.single j (-1 : ℤ)) := by
    intro heq
    have hv := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x i) heq
    simp [hij] at hv
  rw [HahnSeries.coeff_add, HahnSeries.coeff_zero, smul_zVar_eq_single, smul_zVar_eq_single,
    HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne hne_exp, add_zero] at hc
  exact u.ne_zero hc

/-- Complementarity $\frac{v z_j}{u z_i + v z_j} + \frac{u z_i}{v z_j + u z_i} = 1$ for
`i ≠ j`. -/
lemma invAddQuot_comm_of_ne (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (u v : Kˣ) :
    invAddQuot K ((u : K) • zVar K n i) ((v : K) • zVar K n j) +
      invAddQuot K ((v : K) • zVar K n j) ((u : K) • zVar K n i) = 1 :=
  invAddQuot_add_invAddQuot_eq_one K (smul_zVar_add_smul_zVar_ne_zero K hij u v)

/-- Skew-complementarity `Compat (fun y x ↦ -invAddQuot K y x)` on `(u • z_i, v • z_j)` when
`i ≠ j`. -/
lemma compat_neg_invAddQuot_of_ne (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (u v : Kˣ) :
    Compat (fun y x : LSeries K n ↦ -invAddQuot K y x)
      ((u : K) • zVar K n i) ((v : K) • zVar K n j) := by
  rw [compat_iff, ← neg_add, invAddQuot_comm_of_ne K hij u v]

/-- For any injective index map `idx : Fin k → Fin n` and unit profiles `u, v : Fin k → Kˣ`, the
pair family `r ↦ (u r • z_{idx r}, v r • z_{idx r})` satisfies
`OffDiagCompat (fun y x ↦ -invAddQuot K y x)`. -/
lemma offDiagCompat_neg_invAddQuot_of_injective (K : Type*) [Field K] {n k : ℕ}
    {idx : Fin k → Fin n} (hidx : Function.Injective idx) (u v : Fin k → Kˣ) :
    OffDiagCompat (fun y x : LSeries K n ↦ -invAddQuot K y x)
      (fun r : Fin k ↦ ((u r : K) • zVar K n (idx r), (v r : K) • zVar K n (idx r))) := by
  rw [offDiagCompat_iff]
  intro r s hrs a ha b hb
  have hne : idx r ≠ idx s := fun h ↦ hrs (hidx h)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact compat_neg_invAddQuot_of_ne K hne (u r) (u s)
  · exact compat_neg_invAddQuot_of_ne K hne (u r) (v s)
  · exact compat_neg_invAddQuot_of_ne K hne (v r) (u s)
  · exact compat_neg_invAddQuot_of_ne K hne (v r) (v s)

end OffDiagCompatLSeries

/-! ### Explicit Geometric-Series Expansions of Rational Kernels -/

section RationalExpansions

/-- Difference quotient kernel $\frac{b - a}{b + a} = \frac{b}{a + b} - \frac{a}{b + a}$ in
`LSeries K n` (`Zhang_Type_B.tex` line 605). -/
def invAddDiffQuot (K : Type*) [Field K] {n : ℕ} (y x : LSeries K n) : LSeries K n :=
  invAddQuot K x y - invAddQuot K y x

lemma invAddDiffQuot_def (K : Type*) [Field K] {n : ℕ} (y x : LSeries K n) :
    invAddDiffQuot K y x = invAddQuot K x y - invAddQuot K y x := by rfl

lemma invAddDiffQuot_eq_div_of_ne (K : Type*) [Field K] {n : ℕ} {y x : LSeries K n}
    (h : y + x ≠ 0) : invAddDiffQuot K y x = (y - x) / (y + x) := by
  classical
  have hxy : x + y ≠ 0 := by rwa [add_comm]
  rw [invAddDiffQuot_def, invAddQuot_def, invAddQuot_def, ite_eq_right hxy, ite_eq_right h,
    add_comm x y, ← sub_div]

@[simp, grind =]
lemma invAddDiffQuot_neg_self (K : Type*) [Field K] {n : ℕ} (x : LSeries K n) :
    invAddDiffQuot K (-x) x = 0 := by
  classical
  have h1 : x + -x = 0 := add_neg_cancel x
  have h2 : -x + x = 0 := neg_add_cancel x
  rw [invAddDiffQuot_def, invAddQuot_def, invAddQuot_def, ite_eq_left h1, ite_eq_left h2, sub_self]

/-- Formal series $-\sum_{m=0}^\infty (-u)^{-m-1} v^{m+1} z_i^{-m-1} z_j^{m+1}$ in `LSeries K n`
for $i < j$ (`Zhang_Type_B.tex` line 599). -/
def invAddQuotSeriesLt (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : i < j)
    (u v : Kˣ) : LSeries K n where
  coeff g := by
    classical
    exact if ∃ m : ℕ,
        toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ))) = g then
      -((-((u⁻¹ : Kˣ) : K)) ^ (ofLex g i).toNat * (v : K) ^ (ofLex g i).toNat)
    else 0
  isPWO_support' := by
    classical
    let e : ℕ → Lex (Fin n →₀ ℤ) := fun m ↦
      toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ)))
    have hmono : Monotone e := fun a b hab ↦ by
      rcases hab.eq_or_lt with rfl | hlt
      · exact le_rfl
      · refine le_of_lt ⟨i, fun r hr ↦ ?_, ?_⟩
        · simp [e, hr.ne, (hr.trans h).ne]
        · simp [e, h.ne, hlt]
    refine ((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone hmono).mono ?_
    intro g hg
    rw [Function.mem_support] at hg
    split_ifs at hg with hex
    · obtain ⟨m, rfl⟩ := hex; exact ⟨m, Set.mem_univ _, rfl⟩
    · exact absurd rfl hg

/-- Formal series $\sum_{m=0}^\infty (-v)^{-m} u^m z_j^{-m} z_i^m$ in `LSeries K n` for $j < i$
(`Zhang_Type_B.tex` line 601). -/
def invAddQuotSeriesGt (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : j < i)
    (u v : Kˣ) : LSeries K n where
  coeff g := by
    classical
    exact if ∃ m : ℕ,
        toLex (Finsupp.single j (m : ℤ) + Finsupp.single i (-(m : ℤ))) = g then
      (-((v⁻¹ : Kˣ) : K)) ^ (ofLex g j).toNat * (u : K) ^ (ofLex g j).toNat
    else 0
  isPWO_support' := by
    classical
    let e : ℕ → Lex (Fin n →₀ ℤ) := fun m ↦
      toLex (Finsupp.single j (m : ℤ) + Finsupp.single i (-(m : ℤ)))
    have hmono : Monotone e := fun a b hab ↦ by
      rcases hab.eq_or_lt with rfl | hlt
      · exact le_rfl
      · refine le_of_lt ⟨j, fun r hr ↦ ?_, ?_⟩
        · simp [e, hr.ne, (hr.trans h).ne]
        · simp [e, h.ne, hlt]
    refine ((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone hmono).mono ?_
    intro g hg
    rw [Function.mem_support] at hg
    split_ifs at hg with hex
    · obtain ⟨m, rfl⟩ := hex; exact ⟨m, Set.mem_univ _, rfl⟩
    · exact absurd rfl hg

@[simp, grind =]
lemma coeff_invAddQuotSeriesLt_monomial (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : i < j)
    (u v : Kˣ) {k : ℕ} (hk : 1 ≤ k) :
    (invAddQuotSeriesLt K h u v).coeff
        (toLex (Finsupp.single i (k : ℤ)) + -toLex (Finsupp.single j (k : ℤ))) =
      -((-((u⁻¹ : Kˣ) : K)) ^ k * (v : K) ^ k) := by
  classical
  have hex : ∃ r : ℕ,
      toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ) + Finsupp.single j (-((r + 1 : ℕ) : ℤ))) =
        toLex (Finsupp.single i (k : ℤ)) + -toLex (Finsupp.single j (k : ℤ)) :=
    ⟨k - 1, by rw [Nat.sub_add_cancel hk]; simp⟩
  dsimp only [invAddQuotSeriesLt]
  rw [ite_eq_left hex]
  simp [h.ne]

@[simp, grind =]
lemma coeff_invAddQuotSeriesGt_monomial (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : j < i)
    (u v : Kˣ) (m : ℕ) :
    (invAddQuotSeriesGt K h u v).coeff
        (toLex (Finsupp.single j (m : ℤ)) + -toLex (Finsupp.single i (m : ℤ))) =
      (-((v⁻¹ : Kˣ) : K)) ^ m * (u : K) ^ m := by
  classical
  have hex : ∃ r : ℕ,
      toLex (Finsupp.single j (r : ℤ) + Finsupp.single i (-(r : ℤ))) =
        toLex (Finsupp.single j (m : ℤ)) + -toLex (Finsupp.single i (m : ℤ)) :=
    ⟨m, by simp⟩
  dsimp only [invAddQuotSeriesGt]
  rw [ite_eq_left hex]
  simp [h.ne]

/-- Relation between `invAddQuotSeriesLt` and `altTailBKP` for $i < j$. -/
lemma invAddQuotSeriesLt_eq_neg_altTailBKP (K : Type*) [Field K] {n : ℕ} {i j : Fin n}
    (h : i < j) (u v : Kˣ) :
    invAddQuotSeriesLt K h u v = -altTailBKP K i j u v := by
  classical
  ext g
  rw [HahnSeries.coeff_neg, coeff_altTailBKP_of_lt K h]
  dsimp only [invAddQuotSeriesLt]
  have hequiv : (∃ m : ℕ,
      toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ))) = g) ↔
      (∃ k : ℕ, 1 ≤ k ∧ toLex (Finsupp.single i (k : ℤ) + Finsupp.single j (-(k : ℤ))) = g) := by
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨m + 1, Nat.le_add_left 1 m, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k - 1, ?_⟩
      rw [Nat.sub_add_cancel hk]
  by_cases hex : ∃ m : ℕ,
      toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ))) = g
  · rw [ite_eq_left hex, ite_eq_left (hequiv.mp hex)]
    set k := (ofLex g i).toNat
    have hpow : (-((u⁻¹ : Kˣ) : K)) ^ k = ((k : ℤ).negOnePow : K) * ((u⁻¹ : Kˣ) : K) ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, Int.cast_negOnePow_natCast]
    rw [hpow, mul_assoc]
  · rw [ite_eq_right hex, ite_eq_right (mt hequiv.mpr hex), neg_zero]

/-- Relation between `invAddQuotSeriesGt` and `1 - invAddQuotSeriesLt` for $j < i$. -/
lemma invAddQuotSeriesGt_eq_one_sub_lt (K : Type*) [Field K] {n : ℕ} {i j : Fin n}
    (h : j < i) (u v : Kˣ) :
    invAddQuotSeriesGt K h u v = 1 - invAddQuotSeriesLt K h v u := by
  classical
  ext g
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_one]
  dsimp only [invAddQuotSeriesGt, invAddQuotSeriesLt]
  by_cases hg0 : g = 0
  · subst hg0
    have hex0 : ∃ m : ℕ,
        toLex (Finsupp.single j (m : ℤ) + Finsupp.single i (-(m : ℤ))) = (0 : Lex (Fin n →₀ ℤ)) :=
      ⟨0, by apply ofLex.injective; simp⟩
    have hnot : ¬ ∃ m : ℕ,
        toLex (Finsupp.single j ((m + 1 : ℕ) : ℤ) + Finsupp.single i (-((m + 1 : ℕ) : ℤ))) = 0 := by
      rintro ⟨m, hm⟩
      have hv := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x j) hm
      simp [h.ne] at hv; omega
    rw [ite_eq_left hex0, ite_eq_left rfl, ite_eq_right hnot]
    simp
  · rw [ite_eq_right hg0]
    by_cases hex : ∃ m : ℕ, toLex (Finsupp.single j (m : ℤ) + Finsupp.single i (-(m : ℤ))) = g
    · obtain ⟨m, rfl⟩ := hex
      rcases m with _ | m'
      · exfalso; apply hg0; apply ofLex.injective; simp
      · have hex' : ∃ r : ℕ,
            toLex (Finsupp.single j ((r + 1 : ℕ) : ℤ) + Finsupp.single i (-((r + 1 : ℕ) : ℤ))) =
              toLex (Finsupp.single j ((m' + 1 : ℕ) : ℤ) +
                Finsupp.single i (-((m' + 1 : ℕ) : ℤ))) := ⟨m', rfl⟩
        rw [ite_eq_left ⟨m' + 1, rfl⟩, ite_eq_left hex']
        simp [h.ne]
    · have hnot : ¬ ∃ r : ℕ,
          toLex (Finsupp.single j ((r + 1 : ℕ) : ℤ) + Finsupp.single i (-((r + 1 : ℕ) : ℤ))) = g :=
        fun ⟨r, hr⟩ ↦ hex ⟨r + 1, hr⟩
      rw [ite_eq_right hex, ite_eq_right hnot, sub_zero]

/-- Explicit expansion $\frac{v z_j}{u z_i + v z_j} =
-\sum_{m=0}^\infty (-u)^{-m-1} v^{m+1} z_i^{-m-1} z_j^{m+1}$ when $i < j$
(`Zhang_Type_B.tex` line 599). -/
theorem invAddQuot_smul_zVar_of_lt (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : i < j)
    (u v : Kˣ) :
    invAddQuot K ((u : K) • zVar K n i) ((v : K) • zVar K n j) =
      invAddQuotSeriesLt K h u v := by
  classical
  have hne := smul_zVar_add_smul_zVar_ne_zero K h.ne u v
  rw [invAddQuot_def, ite_eq_right hne, div_eq_iff hne]
  symm
  calc invAddQuotSeriesLt K h u v * ((u : K) • zVar K n i + (v : K) • zVar K n j)
      = (u : K) • zVar K n i * invAddQuotSeriesLt K h u v +
          (v : K) • zVar K n j * invAddQuotSeriesLt K h u v := by ring
    _ = (v : K) • zVar K n j := by
      ext g
      rw [HahnSeries.coeff_add, smul_zVar_eq_single, smul_zVar_eq_single,
        HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul]
      set gi := toLex (Finsupp.single i (-1 : ℤ))
      set gj := toLex (Finsupp.single j (-1 : ℤ))
      have hsub_i (m : ℕ) :
          toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ))) =
            g - gi ↔
          toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ))) = g := by
        constructor <;> intro hm <;> apply ofLex.injective <;> ext r
        · have hr := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x r) hm
          simp only [gi, ofLex_toLex, ofLex_sub, Finsupp.add_apply, Finsupp.sub_apply,
            Finsupp.single_apply, Nat.cast_add, Nat.cast_one] at hr ⊢
          rcases eq_or_ne i r with rfl | hir
          · simp_all; omega
          · simp_all
        · have hr := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x r) hm
          simp only [gi, ofLex_toLex, ofLex_sub, Finsupp.add_apply, Finsupp.sub_apply,
            Finsupp.single_apply, Nat.cast_add, Nat.cast_one] at hr ⊢
          rcases eq_or_ne i r with rfl | hir
          · simp_all; omega
          · simp_all
      have hsub_j (m : ℕ) :
          toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ))) =
            g - gj ↔
          toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) +
            Finsupp.single j (-((m + 2 : ℕ) : ℤ))) = g := by
        constructor <;> intro hm <;> apply ofLex.injective <;> ext r
        · have hr := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x r) hm
          simp only [gj, ofLex_toLex, ofLex_sub, Finsupp.add_apply, Finsupp.sub_apply,
            Finsupp.single_apply, Nat.cast_add, Nat.cast_one] at hr ⊢
          rcases eq_or_ne j r with rfl | hjr
          · simp_all; omega
          · simp_all
        · have hr := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x r) hm
          simp only [gj, ofLex_toLex, ofLex_sub, Finsupp.add_apply, Finsupp.sub_apply,
            Finsupp.single_apply, Nat.cast_add, Nat.cast_one] at hr ⊢
          rcases eq_or_ne j r with rfl | hjr
          · simp_all; omega
          · simp_all
      by_cases hgj : g = gj
      · subst hgj
        have hex1 : ∃ m : ℕ,
            toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ))) =
              gj - gi := ⟨0, (hsub_i 0).mpr (by apply ofLex.injective; simp [gj])⟩
        have hnot2 : ¬ ∃ m : ℕ,
            toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ))) =
              gj - gj := by
          rintro ⟨m, hm⟩
          have hv := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x i) hm
          simp [h.ne] at hv; omega
        dsimp only [invAddQuotSeriesLt]
        rw [ite_eq_left hex1, ite_eq_right hnot2, HahnSeries.coeff_single_same]
        have hi_val : (ofLex (gj - gi) i).toNat = 1 := by simp [gi, gj, h.ne]
        rw [hi_val, pow_one, pow_one, mul_zero, add_zero]
        have hu_inv : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := u.mul_inv
        linear_combination (v : K) * hu_inv
      · rw [HahnSeries.coeff_single_of_ne hgj]
        by_cases hex2 : ∃ m : ℕ,
            toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (-((m + 1 : ℕ) : ℤ))) =
              g - gj
        · obtain ⟨m, hm⟩ := hex2
          have hg_eq := (hsub_j m).mp hm
          have hex1 : ∃ r : ℕ,
              toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ) + Finsupp.single j (-((r + 1 : ℕ) : ℤ))) =
                g - gi := ⟨m + 1, (hsub_i (m + 1)).mpr hg_eq⟩
          dsimp only [invAddQuotSeriesLt]
          rw [ite_eq_left hex1, ite_eq_left ⟨m, hm⟩]
          have hi1 : (ofLex (g - gi) i).toNat = m + 2 := by
            rw [← hg_eq]; simp [gi, h.ne]; omega
          have hi2 : (ofLex (g - gj) i).toNat = m + 1 := by
            rw [← hm]; simp [h.ne]
          rw [hi1, hi2]
          have hu_inv : (u : K) * (-((u⁻¹ : Kˣ) : K)) = -1 := by
            rw [mul_neg, u.mul_inv]
          calc (u : K) * -((-((u⁻¹ : Kˣ) : K)) ^ (m + 2) * (v : K) ^ (m + 2)) +
                (v : K) * -((-((u⁻¹ : Kˣ) : K)) ^ (m + 1) * (v : K) ^ (m + 1))
              = -(((u : K) * (-((u⁻¹ : Kˣ) : K))) * (-((u⁻¹ : Kˣ) : K)) ^ (m + 1) *
                  (v : K) ^ (m + 2)) -
                (-((u⁻¹ : Kˣ) : K)) ^ (m + 1) * (v : K) ^ (m + 2) := by ring
            _ = 0 := by rw [hu_inv]; ring
        · have hnot1 : ¬ ∃ r : ℕ,
              toLex (Finsupp.single i ((r + 1 : ℕ) : ℤ) + Finsupp.single j (-((r + 1 : ℕ) : ℤ))) =
                g - gi := by
            rintro ⟨r, hr⟩
            have hgr := (hsub_i r).mp hr
            rcases r with _ | r'
            · apply hgj; rw [← hgr]; apply ofLex.injective; simp [gj]
            · exact hex2 ⟨r', (hsub_j r').mpr hgr⟩
          dsimp only [invAddQuotSeriesLt]
          rw [ite_eq_right hnot1, ite_eq_right hex2, mul_zero, mul_zero, add_zero]

/-- Explicit expansion $\frac{v z_j}{u z_i + v z_j} =
\sum_{m=0}^\infty (-v)^{-m} u^m z_j^{-m} z_i^m$ when $j < i$ (`Zhang_Type_B.tex` line 601). -/
theorem invAddQuot_smul_zVar_of_gt (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : j < i)
    (u v : Kˣ) :
    invAddQuot K ((u : K) • zVar K n i) ((v : K) • zVar K n j) =
      invAddQuotSeriesGt K h u v := by
  have hsum := invAddQuot_comm_of_ne K h.ne' u v
  rw [invAddQuot_smul_zVar_of_lt K h v u] at hsum
  rw [invAddQuotSeriesGt_eq_one_sub_lt K h u v, eq_sub_iff_add_eq]
  exact hsum

/-- Direct link between `invAddQuot` and `-altTailBKP` for $i < j$. -/
lemma invAddQuot_smul_zVar_eq_neg_altTailBKP_of_lt (K : Type*) [Field K] {n : ℕ} {i j : Fin n}
    (h : i < j) (u v : Kˣ) :
    invAddQuot K ((u : K) • zVar K n i) ((v : K) • zVar K n j) = -altTailBKP K i j u v := by
  rw [invAddQuot_smul_zVar_of_lt K h u v, invAddQuotSeriesLt_eq_neg_altTailBKP]

/-- Specialization $\frac{z_j}{z_i - z_j} = -\mathrm{invAddQuot}\ K\ z_i\ (-z_j)$ for $i < j$ and
$j < i$ (`Zhang_Type_B.tex` lines 608--612). -/
lemma neg_invAddQuot_zVar_neg_zVar_of_lt (K : Type*) [Field K] {n : ℕ} {i j : Fin n}
    (h : i < j) :
    -invAddQuot K (zVar K n i) (-zVar K n j) =
      altTailBKP K i j 1 (-1) := by
  have h1 : ((1 : Kˣ) : K) • zVar K n i = zVar K n i := by simp
  have h2 : ((-1 : Kˣ) : K) • zVar K n j = -zVar K n j := by simp
  rw [← h1, ← h2, invAddQuot_smul_zVar_eq_neg_altTailBKP_of_lt K h 1 (-1), neg_neg]

lemma neg_invAddQuot_zVar_neg_zVar_of_gt (K : Type*) [Field K] {n : ℕ} {i j : Fin n}
    (h : j < i) :
    -invAddQuot K (zVar K n i) (-zVar K n j) =
      -invAddQuotSeriesGt K h 1 (-1) := by
  have h1 : ((1 : Kˣ) : K) • zVar K n i = zVar K n i := by simp
  have h2 : ((-1 : Kˣ) : K) • zVar K n j = -zVar K n j := by simp
  rw [← h1, ← h2, invAddQuot_smul_zVar_of_gt K h 1 (-1)]

/-- Explicit formula for $\frac{y_i - x_j}{y_i + x_j}$ (`invAddDiffQuot`) on
$y_i = u z_i, x_j = v z_j$ (`Zhang_Type_B.tex` lines 618--622). -/
lemma invAddDiffQuot_smul_zVar_of_lt (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : i < j)
    (u v : Kˣ) :
    invAddDiffQuot K ((u : K) • zVar K n i) ((v : K) • zVar K n j) =
      1 + 2 * altTailBKP K i j u v := by
  rw [invAddDiffQuot_def, invAddQuot_smul_zVar_of_gt K h v u,
    invAddQuot_smul_zVar_eq_neg_altTailBKP_of_lt K h u v, invAddQuotSeriesGt_eq_one_sub_lt K h v u,
    invAddQuotSeriesLt_eq_neg_altTailBKP K h u v]
  ring

lemma invAddDiffQuot_smul_zVar_of_gt (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : j < i)
    (u v : Kˣ) :
    invAddDiffQuot K ((u : K) • zVar K n i) ((v : K) • zVar K n j) =
      -1 - 2 * altTailBKP K j i v u := by
  rw [invAddDiffQuot_def, invAddQuot_smul_zVar_eq_neg_altTailBKP_of_lt K h v u,
    invAddQuot_smul_zVar_of_gt K h u v, invAddQuotSeriesGt_eq_one_sub_lt K h u v,
    invAddQuotSeriesLt_eq_neg_altTailBKP K h v u]
  ring

/-- Specialization $\frac{z_i + z_j}{z_i - z_j} = \mathrm{invAddDiffQuot}\ K\ z_i\ (-z_j)$
(`Zhang_Type_B.tex` lines 613--617). -/
lemma invAddDiffQuot_zVar_neg_zVar_of_lt (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : i < j) :
    invAddDiffQuot K (zVar K n i) (-zVar K n j) = 1 + 2 * altTailBKP K i j 1 (-1) := by
  have h1 : ((1 : Kˣ) : K) • zVar K n i = zVar K n i := by simp
  have h2 : ((-1 : Kˣ) : K) • zVar K n j = -zVar K n j := by simp
  rw [← h1, ← h2, invAddDiffQuot_smul_zVar_of_lt K h 1 (-1)]

lemma invAddDiffQuot_zVar_neg_zVar_of_gt (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : j < i) :
    invAddDiffQuot K (zVar K n i) (-zVar K n j) = -1 - 2 * altTailBKP K j i (-1) 1 := by
  have h1 : ((1 : Kˣ) : K) • zVar K n i = zVar K n i := by simp
  have h2 : ((-1 : Kˣ) : K) • zVar K n j = -zVar K n j := by simp
  rw [← h1, ← h2, invAddDiffQuot_smul_zVar_of_gt K h 1 (-1)]

end RationalExpansions

/-! ### BKP Formal Series $s_0(w, z)$, $s(w, z)$, and $t_0(z)$ in `LSeries K n` -/

section BKPSeries

/-- Summable bivariate power family $(m, p) \mapsto c(m, p) u^{m+1} v^{p+1}$ in `LSeries K n`
when $0 < u.\mathrm{orderTop}$ and $0 < v.\mathrm{orderTop}$ (returning $0$ outside positive-order
arguments). -/
def posOrderBivSeries (K : Type*) [Field K] {n : ℕ} (c : ℕ → ℕ → K)
    (x y : LSeries K n) : LSeries K n :=
  if 0 < x⁻¹.orderTop then
    if 0 < y⁻¹.orderTop then
      ((SummableFamily.smulFamily (fun q : ℕ × ℕ ↦ c (q.1 + 1) (q.2 + 1))
        (SummableFamily.mul (SummableFamily.powers x⁻¹) (SummableFamily.powers y⁻¹))).hsum) *
        (x⁻¹ * y⁻¹)
    else 0
  else 0

/-- Definitional unfolding of `posOrderBivSeries`. -/
lemma posOrderBivSeries_def (K : Type*) [Field K] {n : ℕ} (c : ℕ → ℕ → K)
    (x y : LSeries K n) :
    posOrderBivSeries K c x y =
      if 0 < x⁻¹.orderTop then
        if 0 < y⁻¹.orderTop then
          ((SummableFamily.smulFamily (fun q : ℕ × ℕ ↦ c (q.1 + 1) (q.2 + 1))
            (SummableFamily.mul (SummableFamily.powers x⁻¹)
              (SummableFamily.powers y⁻¹))).hsum) * (x⁻¹ * y⁻¹)
        else 0
      else 0 := by rfl

/-- Summable univariate power series $\sum_{m=1}^\infty c(m) x^{-m}$ in `LSeries K n` when
$0 < (x^{-1}).\mathrm{orderTop}$ (returning $0$ otherwise). -/
def posOrderUnivSeries (K : Type*) [Field K] {n : ℕ} (c : ℕ → K) (x : LSeries K n) :
    LSeries K n :=
  if 0 < x⁻¹.orderTop then
    (SummableFamily.smulFamily (fun m : ℕ ↦ c (m + 1)) (SummableFamily.powers x⁻¹)).hsum * x⁻¹
  else 0

/-- Definitional unfolding of `posOrderUnivSeries`. -/
lemma posOrderUnivSeries_def (K : Type*) [Field K] {n : ℕ} (c : ℕ → K) (x : LSeries K n) :
    posOrderUnivSeries K c x =
      if 0 < x⁻¹.orderTop then
        (SummableFamily.smulFamily (fun m : ℕ ↦ c (m + 1)) (SummableFamily.powers x⁻¹)).hsum * x⁻¹
      else 0 := by rfl

lemma orderTop_neg_LSeries (K : Type*) [Field K] {n : ℕ} (x : LSeries K n) :
    (-x).orderTop = x.orderTop := by simp

/-- Formal BKP series $s_0(w, z) = \sum_{m,p \ge 1} a^{BKP}_{m,p} ((-w)^{-m} z^{-p} -
(-w)^{-p} z^{-m})$ in `LSeries K n` (`Zhang_Type_B.tex` line 664). -/
def s0BKP (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K) (w z : LSeries K n) : LSeries K n :=
  posOrderBivSeries K (fun m p ↦ aBKP m p - aBKP p m) (-w) z

lemma s0BKP_def (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K) (w z : LSeries K n) :
    s0BKP K aBKP w z = posOrderBivSeries K (fun m p ↦ aBKP m p - aBKP p m) (-w) z := by rfl

/-- Shifted BKP skew-symmetric series $s(w, z) = s_0(-w, z) =
\sum_{m,p \ge 1} a^{BKP}_{m,p} (w^{-m} z^{-p} - w^{-p} z^{-m})$ (`Zhang_Type_B.tex` lines 255 and
690). -/
def sBKP (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K) (w z : LSeries K n) : LSeries K n :=
  s0BKP K aBKP (-w) z

lemma sBKP_def (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K) (w z : LSeries K n) :
    sBKP K aBKP w z = s0BKP K aBKP (-w) z := by rfl

/-- Formal BKP series $t_0(z) = \sum_{m=1}^\infty a^{BKP}_{m,0} z^{-m}$ in `LSeries K n`
(`Zhang_Type_B.tex` lines 255 and 666). -/
def t0BKP (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K) (z : LSeries K n) : LSeries K n :=
  posOrderUnivSeries K (fun m ↦ aBKP m 0) z

lemma t0BKP_def (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K) (z : LSeries K n) :
    t0BKP K aBKP z = posOrderUnivSeries K (fun m ↦ aBKP m 0) z := by rfl

private lemma summableFamily_hsum_neg {Γ R α : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [CommRing R] (F : SummableFamily Γ R α) :
    (-F).hsum = -F.hsum := by
  have h : ((0 : SummableFamily Γ R α) - F).hsum =
      (0 : SummableFamily Γ R α).hsum - F.hsum := SummableFamily.hsum_sub
  rwa [zero_sub, SummableFamily.hsum_zero, zero_sub] at h

/-- `sBKP K aBKP` is skew-symmetric for every coefficient table `aBKP`:
$s(z, w) = -s(w, z)$. -/
theorem sBKP_swap (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K) (w z : LSeries K n) :
    sBKP K aBKP z w = -sBKP K aBKP w z := by
  rw [sBKP_def, sBKP_def, s0BKP_def, s0BKP_def, neg_neg, neg_neg]
  dsimp only [posOrderBivSeries]
  by_cases hw : 0 < w⁻¹.orderTop
  · by_cases hz : 0 < z⁻¹.orderTop
    · rw [ite_eq_left hz, ite_eq_left hw, ite_eq_left hw, ite_eq_left hz]
      set F₁ := SummableFamily.smulFamily (fun q : ℕ × ℕ ↦ aBKP (q.1 + 1) (q.2 + 1) -
          aBKP (q.2 + 1) (q.1 + 1))
        (SummableFamily.mul (SummableFamily.powers z⁻¹) (SummableFamily.powers w⁻¹))
      set F₂ := SummableFamily.smulFamily (fun q : ℕ × ℕ ↦ aBKP (q.1 + 1) (q.2 + 1) -
          aBKP (q.2 + 1) (q.1 + 1))
        (SummableFamily.mul (SummableFamily.powers w⁻¹) (SummableFamily.powers z⁻¹))
      have hswap : SummableFamily.Equiv (Equiv.prodComm ℕ ℕ) F₁ = -F₂ := by
        apply SummableFamily.ext
        rintro ⟨a, b⟩
        change (aBKP (b + 1) (a + 1) - aBKP (a + 1) (b + 1)) •
            (SummableFamily.powers z⁻¹ b * SummableFamily.powers w⁻¹ a) =
          -((aBKP (a + 1) (b + 1) - aBKP (b + 1) (a + 1)) •
            (SummableFamily.powers w⁻¹ a * SummableFamily.powers z⁻¹ b))
        rw [SummableFamily.powers_of_orderTop_pos hz, SummableFamily.powers_of_orderTop_pos hw,
          ← neg_smul, show -(aBKP (a + 1) (b + 1) - aBKP (b + 1) (a + 1)) =
            aBKP (b + 1) (a + 1) - aBKP (a + 1) (b + 1) by ring, mul_comm (z⁻¹ ^ b)]
      have hhsum : F₁.hsum = -F₂.hsum := by
        rw [← SummableFamily.hsum_equiv (Equiv.prodComm ℕ ℕ) F₁, hswap, summableFamily_hsum_neg]
      rw [hhsum, mul_comm z⁻¹ w⁻¹, neg_mul]
    · rw [ite_eq_right hz, ite_eq_left hw, ite_eq_right hz, neg_zero]
  · by_cases hz : 0 < z⁻¹.orderTop
    · rw [ite_eq_left hz, ite_eq_right hw, ite_eq_right hw, neg_zero]
    · rw [ite_eq_right hz, ite_eq_right hw, neg_zero]

/-- `0 < ((u • z_i)⁻¹).orderTop` in `LSeries K n` since `(u • z_i)⁻¹ = u⁻¹ • z_i⁻¹` has strictly
positive lexicographic exponent `Finsupp.single i 1 > 0`. -/
lemma orderTop_inv_smul_zVar_pos (K : Type*) [Field K] {n : ℕ} (i : Fin n) (u : Kˣ) :
    0 < (((u : K) • zVar K n i)⁻¹).orderTop := by
  have hinv : ((u : K) • zVar K n i)⁻¹ =
      HahnSeries.single (toLex (Finsupp.single i (1 : ℤ))) ((u⁻¹ : Kˣ) : K) := by
    rw [smul_zVar_eq_single, HahnSeries.inv_single]
    congr 1
    · apply ofLex.injective; simp
    · exact (Units.val_inv_eq_inv_val u).symm
  rw [hinv, HahnSeries.orderTop_single u⁻¹.ne_zero]
  refine WithTop.coe_pos.mpr ⟨i, fun r hr ↦ ?_, ?_⟩
  · simp [hr.ne]
  · simp

private lemma single_one_pow {K : Type*} [Field K] {n : ℕ} (i : Fin n) (c : K) (r : ℕ) :
    (HahnSeries.single (toLex (Finsupp.single i (1 : ℤ))) c : LSeries K n) ^ r =
      HahnSeries.single (toLex (Finsupp.single i (r : ℤ))) (c ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, pow_succ]
    refine congrArg (fun g ↦ HahnSeries.single g (c ^ r * c)) (ofLex.injective (Finsupp.ext ?_))
    intro k
    rcases eq_or_ne i k with rfl | hik <;> simp_all

/-- Evaluation of `t0BKP` on `u • z_i` agrees with the explicit monomial sum
$\sum_{m=1}^\infty a^{BKP}_{m,0} u^{-m} z_i^{-m}$. -/
lemma coeff_t0BKP_smul_zVar (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (i : Fin n) (u : Kˣ) (m : ℕ) :
    (t0BKP K aBKP ((u : K) • zVar K n i)).coeff
        (toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ))) =
      aBKP (m + 1) 0 * ((u⁻¹ : Kˣ) : K) ^ (m + 1) := by
  have hpos := orderTop_inv_smul_zVar_pos K i u
  set si : LSeries K n := HahnSeries.single (toLex (Finsupp.single i (1 : ℤ))) ((u⁻¹ : Kˣ) : K)
  have hinv : ((u : K) • zVar K n i)⁻¹ = si := by
    rw [smul_zVar_eq_single, HahnSeries.inv_single]
    congr 1
    · apply ofLex.injective; simp
    · exact (Units.val_inv_eq_inv_val u).symm
  have hpos_si : 0 < si.orderTop := hinv ▸ hpos
  rw [t0BKP_def, posOrderUnivSeries, ite_eq_left hpos, mul_comm, hinv, HahnSeries.coeff_single_mul]
  have hsub : toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ)) - toLex (Finsupp.single i (1 : ℤ)) =
      toLex (Finsupp.single i (m : ℤ)) := by
    apply ofLex.injective; ext (k : Fin n); rcases eq_or_ne i k with rfl | hik <;> simp_all
  rw [hsub, SummableFamily.coeff_hsum_eq_sum_of_subset (t := {m})]
  · rw [Finset.sum_singleton]
    change ((u⁻¹ : Kˣ) : K) * (aBKP (m + 1) 0 • SummableFamily.powers si m).coeff
        (toLex (Finsupp.single i (m : ℤ))) =
      aBKP (m + 1) 0 * ((u⁻¹ : Kˣ) : K) ^ (m + 1)
    rw [SummableFamily.powers_of_orderTop_pos hpos_si, single_one_pow,
      HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single_same]
    ring
  · intro r hr
    rw [Set.mem_ofPred_eq] at hr
    rw [Finset.mem_coe, Finset.mem_singleton]
    change (aBKP (r + 1) 0 • SummableFamily.powers si r).coeff
        (toLex (Finsupp.single i (m : ℤ))) ≠ 0 at hr
    rw [SummableFamily.powers_of_orderTop_pos hpos_si, single_one_pow,
      HahnSeries.coeff_smul, smul_eq_mul] at hr
    by_contra hrm
    have hne : toLex (Finsupp.single i (m : ℤ)) ≠ toLex (Finsupp.single i (r : ℤ)) := by
      intro heq
      have hv := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x i) heq
      simp at hv; omega
    rw [HahnSeries.coeff_single_of_ne hne, mul_zero] at hr
    exact hr rfl

/-- Evaluation of `s0BKP` on distinct variables `(u • z_i, v • z_j)` (`i ≠ j`) agrees with
$\sum_{m,p \ge 1} (a^{BKP}_{m,p} - a^{BKP}_{p,m}) (-u)^{-m} v^{-p} z_i^{-m} z_j^{-p}$. -/
lemma coeff_s0BKP_smul_zVar (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    {i j : Fin n} (hij : i ≠ j) (u v : Kˣ) (m p : ℕ) :
    (s0BKP K aBKP ((u : K) • zVar K n i) ((v : K) • zVar K n j)).coeff
        (toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j ((p + 1 : ℕ) : ℤ))) =
      (aBKP (m + 1) (p + 1) - aBKP (p + 1) (m + 1)) *
        ((-((u⁻¹ : Kˣ) : K)) ^ (m + 1) * ((v⁻¹ : Kˣ) : K) ^ (p + 1)) := by
  have hu_eq : -((u : K) • zVar K n i) = ((-u : Kˣ) : K) • zVar K n i := by simp
  have hpos_i := orderTop_inv_smul_zVar_pos K i (-u)
  have hpos_j := orderTop_inv_smul_zVar_pos K j v
  set si : LSeries K n := HahnSeries.single (toLex (Finsupp.single i (1 : ℤ))) (-((u⁻¹ : Kˣ) : K))
  set sj : LSeries K n := HahnSeries.single (toLex (Finsupp.single j (1 : ℤ))) ((v⁻¹ : Kˣ) : K)
  have hinv_i : (((-u : Kˣ) : K) • zVar K n i)⁻¹ = si := by
    rw [smul_zVar_eq_single, HahnSeries.inv_single]
    congr 1
    · apply ofLex.injective; simp
    · simp [Units.val_inv_eq_inv_val]
  have hinv_j : ((v : K) • zVar K n j)⁻¹ = sj := by
    rw [smul_zVar_eq_single, HahnSeries.inv_single]
    congr 1
    · apply ofLex.injective; simp
    · exact (Units.val_inv_eq_inv_val v).symm
  have hpos_si : 0 < si.orderTop := hinv_i ▸ hpos_i
  have hpos_sj : 0 < sj.orderTop := hinv_j ▸ hpos_j
  rw [s0BKP_def, hu_eq, posOrderBivSeries, ite_eq_left hpos_i, ite_eq_left hpos_j, mul_comm,
    hinv_i, hinv_j, HahnSeries.single_mul_single, HahnSeries.coeff_single_mul]
  have hsub : toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j ((p + 1 : ℕ) : ℤ)) -
        (toLex (Finsupp.single i (1 : ℤ)) + toLex (Finsupp.single j (1 : ℤ))) =
      toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) := by
    apply ofLex.injective; ext (k : Fin n)
    rcases eq_or_ne i k with rfl | hik
    · simp [hij]
    · rcases eq_or_ne j k with rfl | hjk <;> simp_all
  rw [hsub, SummableFamily.coeff_hsum_eq_sum_of_subset (t := {(m, p)})]
  · rw [Finset.sum_singleton]
    change (-((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) *
        ((aBKP (m + 1) (p + 1) - aBKP (p + 1) (m + 1)) •
          (SummableFamily.powers si m * SummableFamily.powers sj p)).coeff
          (toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ))) = _
    rw [SummableFamily.powers_of_orderTop_pos hpos_si,
      SummableFamily.powers_of_orderTop_pos hpos_sj, single_one_pow, single_one_pow,
      HahnSeries.single_mul_single, HahnSeries.coeff_smul, smul_eq_mul,
      show toLex (Finsupp.single i (m : ℤ)) + toLex (Finsupp.single j (p : ℤ)) =
        toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) from rfl,
      HahnSeries.coeff_single_same]
    ring
  · rintro ⟨a, b⟩ hab
    rw [Set.mem_ofPred_eq] at hab
    rw [Finset.mem_coe, Finset.mem_singleton]
    change ((aBKP (a + 1) (b + 1) - aBKP (b + 1) (a + 1)) •
        (SummableFamily.powers si a * SummableFamily.powers sj b)).coeff
        (toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ))) ≠ 0 at hab
    rw [SummableFamily.powers_of_orderTop_pos hpos_si,
      SummableFamily.powers_of_orderTop_pos hpos_sj, single_one_pow, single_one_pow,
      HahnSeries.single_mul_single, HahnSeries.coeff_smul, smul_eq_mul] at hab
    by_contra hne_ab
    have hne_exp : toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) ≠
        toLex (Finsupp.single i (a : ℤ)) + toLex (Finsupp.single j (b : ℤ)) := by
      intro heq
      have hi := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x i) heq
      have hj := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x j) heq
      simp [hij, hij.symm] at hi hj
      exact hne_ab (Prod.ext (by omega) (by omega))
    rw [HahnSeries.coeff_single_of_ne hne_exp, mul_zero] at hab
    exact hab rfl

end BKPSeries

/-! ### Concrete Laurent Series Versions of `Lemma \ref{GEQ}` and `\eqref{GNCi}` -/

section ConcreteLemmaGEQ

/-- Concrete Laurent series kernel $f(y, x) = 2 s(y, x) + 2 t(y) - 2 t(x) + \frac{y - x}{y + x}$ on
`LSeries K n` (`Zhang_Type_B.tex` lines 241 and 678). -/
def fKernelLSeries (K : Type*) [Field K] {n : ℕ}
    (s : LSeries K n → LSeries K n → LSeries K n) (t : LSeries K n → LSeries K n)
    (y x : LSeries K n) : LSeries K n :=
  fComb s t (fun a b ↦ -invAddQuot K a b) y x

/-- Concrete Laurent series kernel $g(y, x) = s(y, x) + 2 t(y)(1 - t(x)) - \frac{x}{y + x}$ on
`LSeries K n` (`Zhang_Type_B.tex` lines 242 and 679). -/
def gKernelLSeries (K : Type*) [Field K] {n : ℕ}
    (s : LSeries K n → LSeries K n → LSeries K n) (t : LSeries K n → LSeries K n)
    (y x : LSeries K n) : LSeries K n :=
  gComb s t (fun a b ↦ -invAddQuot K a b) y x

lemma fKernelLSeries_eq (K : Type*) [Field K] {n : ℕ}
    (s : LSeries K n → LSeries K n → LSeries K n) (t : LSeries K n → LSeries K n)
    (y x : LSeries K n) :
    fKernelLSeries K s t y x = 2 * s y x + 2 * t y - 2 * t x + invAddDiffQuot K y x := by
  rw [fKernelLSeries, fComb_def, invAddDiffQuot_def]; ring

lemma gKernelLSeries_eq (K : Type*) [Field K] {n : ℕ}
    (s : LSeries K n → LSeries K n → LSeries K n) (t : LSeries K n → LSeries K n)
    (y x : LSeries K n) :
    gKernelLSeries K s t y x = s y x + 2 * t y * (1 - t x) - invAddQuot K y x := by
  rw [gKernelLSeries, gComb_def]; ring

private lemma isUnit_two_LSeries (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    IsUnit (2 : LSeries K n) := by
  refine isUnit_iff_ne_zero.mpr fun h2 ↦ ?_
  have hc := congrArg (fun f : LSeries K n ↦ f.coeff 0) h2
  have htwo : (2 : LSeries K n) = 1 + 1 := one_add_one_eq_two.symm
  rw [htwo, HahnSeries.coeff_add, HahnSeries.coeff_one, ite_eq_left rfl,
    HahnSeries.coeff_zero, one_add_one_eq_two] at hc
  exact two_ne_zero hc

/-- **`Lemma \ref{GEQ}`** (`Zhang_Type_B.tex` lines 675--689): over `LSeries K n` (`CharZero K`),
for any skew-symmetric formal series kernel `s`, arbitrary series map `t`, distinct coordinate
indices `idx : Fin k → Fin n`, and unit profiles `u, v : Fin k → Kˣ` defining pairs
`(x_r, y_r) = (u_r z_{idx(r)}, v_r z_{idx(r)})`, the signed $S_k'$ cycle sums of `fKernelLSeries`
and `gKernelLSeries` satisfy $\mathrm{LHS} = 2^k \cdot \mathrm{RHS}$. -/
theorem lemma_GEQ (K : Type*) [Field K] [CharZero K] {n k : ℕ} [NeZero k]
    {s : LSeries K n → LSeries K n → LSeries K n} (hs : ∀ x y, s y x = -s x y)
    (t : LSeries K n → LSeries K n) {idx : Fin k → Fin n} (hidx : Function.Injective idx)
    (u v : Fin k → Kˣ) :
    let p : Fin k → LSeries K n × LSeries K n :=
      fun r ↦ ((u r : K) • zVar K n (idx r), (v r : K) • zVar K n (idx r))
    (∑ ε : Fin k → ℤˣ, ∑ σ ∈ snPrimeFinset k,
      ∏ i : Fin k, ((ε (σ i) : ℤ) : LSeries K n) *
        fKernelLSeries K s t (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1)))) =
      (2 : LSeries K n) ^ k * ∑ ε : Fin k → ℤˣ, ∑ σ ∈ snPrimeFinset k,
        ∏ i : Fin k, ((ε (σ i) : ℤ) : LSeries K n) *
          gKernelLSeries K s t (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1))) := by
  intro p
  have h2 : IsUnit (2 : LSeries K n) := isUnit_two_LSeries K n
  have hp : OffDiagCompat (fun a b : LSeries K n ↦ -invAddQuot K a b) p :=
    offDiagCompat_neg_invAddQuot_of_injective K hidx u v
  have habs := lemma_GEQ_abstract h2 hs t p hp
  rw [combW_def, combZ_def, combSum_def, combSum_def] at habs
  exact habs

/-- Subtype-sum formulation of `lemma_GEQ` over `σ : SnPrime k` for any `[Fintype (SnPrime k)]`. -/
theorem lemma_GEQ_SnPrime (K : Type*) [Field K] [CharZero K] {n k : ℕ} [NeZero k]
    [Fintype (SnPrime k)]
    {s : LSeries K n → LSeries K n → LSeries K n} (hs : ∀ x y, s y x = -s x y)
    (t : LSeries K n → LSeries K n) {idx : Fin k → Fin n} (hidx : Function.Injective idx)
    (u v : Fin k → Kˣ) :
    let p : Fin k → LSeries K n × LSeries K n :=
      fun r ↦ ((u r : K) • zVar K n (idx r), (v r : K) • zVar K n (idx r))
    (∑ ε : Fin k → ℤˣ, ∑ σ : SnPrime k,
      ∏ i : Fin k, ((ε (σ.1 i) : ℤ) : LSeries K n) *
        fKernelLSeries K s t (slotRight p ε (σ.1 i)) (slotLeft p ε (σ.1 (i + 1)))) =
      (2 : LSeries K n) ^ k * ∑ ε : Fin k → ℤˣ, ∑ σ : SnPrime k,
        ∏ i : Fin k, ((ε (σ.1 i) : ℤ) : LSeries K n) *
          gKernelLSeries K s t (slotRight p ε (σ.1 i)) (slotLeft p ε (σ.1 (i + 1))) := by
  intro p
  have h := lemma_GEQ K hs t hidx u v
  dsimp only at h
  simp_rw [sum_snPrimeFinset_eq_sum_SnPrime] at h
  exact h

/-- **`Lemma \ref{GNCi}`** (`Zhang_Type_B.tex` lines 238--253): Section 1 statement of
`lemma_GEQ` for $k = n$ at the identity coordinate indexing `idx = id`. -/
theorem lemma_GNCi (K : Type*) [Field K] [CharZero K] (n : ℕ) [NeZero n]
    {s : LSeries K n → LSeries K n → LSeries K n} (hs : ∀ x y, s y x = -s x y)
    (t : LSeries K n → LSeries K n) (u v : Fin n → Kˣ) :
    let p : Fin n → LSeries K n × LSeries K n :=
      fun r ↦ ((u r : K) • zVar K n r, (v r : K) • zVar K n r)
    (∑ ε : Fin n → ℤˣ, ∑ σ ∈ snPrimeFinset n,
      ∏ i : Fin n, ((ε (σ i) : ℤ) : LSeries K n) *
        fKernelLSeries K s t (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1)))) =
      (2 : LSeries K n) ^ n * ∑ ε : Fin n → ℤˣ, ∑ σ ∈ snPrimeFinset n,
        ∏ i : Fin n, ((ε (σ i) : ℤ) : LSeries K n) *
          gKernelLSeries K s t (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1))) :=
  lemma_GEQ K hs t Function.injective_id u v

/-- Specialization of `lemma_GNCi` at $x_r = z_r, y_r = -z_r$, where
$\xi_r^{(1-\epsilon_r)/2}(y_r) = -\epsilon_r z_r$ and
$\xi_r^{(1-\epsilon_r)/2}(x_r) = \epsilon_r z_r$ (`Zhang_Type_B.tex` lines 255 and 690). -/
theorem lemma_GEQ_zVar (K : Type*) [Field K] [CharZero K] (n : ℕ) [NeZero n]
    {s : LSeries K n → LSeries K n → LSeries K n} (hs : ∀ x y, s y x = -s x y)
    (t : LSeries K n → LSeries K n) :
    (∑ ε : Fin n → ℤˣ, ∑ σ ∈ snPrimeFinset n,
      ∏ i : Fin n, ((ε (σ i) : ℤ) : LSeries K n) *
        fKernelLSeries K s t (-(((ε (σ i) : ℤ) : K) • zVar K n (σ i)))
          (((ε (σ (i + 1)) : ℤ) : K) • zVar K n (σ (i + 1)))) =
      (2 : LSeries K n) ^ n * ∑ ε : Fin n → ℤˣ, ∑ σ ∈ snPrimeFinset n,
        ∏ i : Fin n, ((ε (σ i) : ℤ) : LSeries K n) *
          gKernelLSeries K s t (-(((ε (σ i) : ℤ) : K) • zVar K n (σ i)))
            (((ε (σ (i + 1)) : ℤ) : K) • zVar K n (σ (i + 1))) := by
  have hinst := lemma_GNCi K n hs t (fun _ ↦ 1) (fun _ ↦ -1)
  dsimp only at hinst
  set p : Fin n → LSeries K n × LSeries K n :=
    fun r ↦ (((1 : Kˣ) : K) • zVar K n r, ((-1 : Kˣ) : K) • zVar K n r)
  have hslotR (ε : Fin n → ℤˣ) (r : Fin n) :
      slotRight p ε r = -(((ε r : ℤ) : K) • zVar K n r) := by
    rw [slotRight_def]
    rcases Int.units_eq_one_or (ε r) with h | h <;> simp [p, h]
  have hslotL (ε : Fin n → ℤˣ) (r : Fin n) :
      slotLeft p ε r = ((ε r : ℤ) : K) • zVar K n r := by
    rw [slotLeft_def]
    rcases Int.units_eq_one_or (ε r) with h | h <;> simp [p, h]
  simp_rw [hslotR, hslotL] at hinst
  exact hinst

/-- BKP specialization of `lemma_GEQ_zVar` with $s = \mathrm{sBKP}\ K\ a^{BKP}$ and
$t = \mathrm{t0BKP}\ K\ a^{BKP}$ (`Zhang_Type_B.tex` lines 255 and 668--690). -/
theorem lemma_GEQ_bkp (K : Type*) [Field K] [CharZero K] (n : ℕ) [NeZero n]
    (aBKP : ℕ → ℕ → K) :
    (∑ ε : Fin n → ℤˣ, ∑ σ ∈ snPrimeFinset n,
      ∏ i : Fin n, ((ε (σ i) : ℤ) : LSeries K n) *
        fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
          (-(((ε (σ i) : ℤ) : K) • zVar K n (σ i)))
          (((ε (σ (i + 1)) : ℤ) : K) • zVar K n (σ (i + 1)))) =
      (2 : LSeries K n) ^ n * ∑ ε : Fin n → ℤˣ, ∑ σ ∈ snPrimeFinset n,
        ∏ i : Fin n, ((ε (σ i) : ℤ) : LSeries K n) *
          gKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
            (-(((ε (σ i) : ℤ) : K) • zVar K n (σ i)))
            (((ε (σ (i + 1)) : ℤ) : K) • zVar K n (σ (i + 1))) :=
  lemma_GEQ_zVar K n (sBKP_swap K aBKP) (t0BKP K aBKP)

end ConcreteLemmaGEQ

end Papers.arxiv_2506_00451

end
