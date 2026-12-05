module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.LowerBound

/-!
# Conditional Block Weights, First-Visit Probe Automaton, and Subblock Concentration

Provides conditional block transition weights (`blockWeightSeq`), prefix-suffix factorization for
`markovSeqWeight`, the first-visit probe automaton (`ProbeState`, `probeStep`, `runProbe`), trial
streak predicates (`trialAllSaw1`, `anyTrialPasses`), and subblock `markovSeqPMF` concentration
bounds used by the explicit finite-state recurrent witness for `LowerBound.lean`.
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Conditional block transition weights and prefix-suffix factorization -/

/-- Append a single bit to the end of a length-`t` Boolean sequence. -/
@[expose] def snocSeq {t : ℕ} (y : Fin t → Bool) (b : Bool) : Fin (t + 1) → Bool :=
  fun idx ↦ if hi : idx.1 < t then y ⟨idx.1, hi⟩ else b

private def snocEquiv (t : ℕ) : (Fin (t + 1) → Bool) ≃ (Fin t → Bool) × Bool where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last t))
  invFun p := snocSeq p.1 p.2
  left_inv x := by
    ext i; dsimp [snocSeq]; split_ifs with hi
    · rfl
    · exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (funext fun i ↦ by simp [snocSeq, i.2]) (by simp [snocSeq])

/-- Recover any length-`(t + 1)` Boolean sequence as `snocSeq` of its prefix and last bit. -/
lemma snocSeq_castSucc_last {t : ℕ} (x : Fin (t + 1) → Bool) :
    snocSeq (fun i : Fin t ↦ x i.castSucc) (x (Fin.last t)) = x :=
  (snocEquiv t).left_inv x

private lemma snocSeq_zero {n : ℕ} (z : Fin (n + 1) → Bool) (b : Bool) :
    snocSeq z b 0 = z 0 := by simp [snocSeq]

private lemma snocSeq_tail {n : ℕ} (z : Fin (n + 1) → Bool) (b : Bool) :
    (fun i : Fin (n + 1) ↦ snocSeq z b i.succ) = snocSeq (fun i : Fin n ↦ z i.succ) b := by
  ext i; simp only [snocSeq, Fin.val_succ]; split_ifs <;> first | rfl | omega

private def consSeq {n : ℕ} (b : Bool) (z : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i ↦ if _ : i.1 = 0 then b else z ⟨i.1 - 1, by omega⟩

private def consEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun z := (z 0, fun i ↦ z i.succ)
  invFun p := consSeq p.1 p.2
  left_inv z := by
    ext i; dsimp [consSeq]; split_ifs with h0
    · exact congrArg z (Fin.ext h0.symm)
    · exact congrArg z (Fin.ext (by dsimp; omega))
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

/-- Extract the length-`a` prefix of a length-`(a + b)` Boolean sequence. -/
@[expose] def prefixOf (a b : ℕ) (x : Fin (a + b) → Bool) : Fin a → Bool :=
  fun i ↦ x ⟨i.1, by omega⟩

/-- Extract the length-`b` suffix of a length-`(a + b)` Boolean sequence. -/
@[expose] def suffixOf (a b : ℕ) (x : Fin (a + b) → Bool) : Fin b → Bool :=
  fun j ↦ x ⟨a + j.1, by omega⟩

/-- Pointwise evaluation of `prefixOf`. -/
@[simp] lemma prefixOf_apply (a b : ℕ) (x : Fin (a + b) → Bool) (i : Fin a) :
    prefixOf a b x i = x ⟨i.1, by omega⟩ := rfl

/-- Pointwise evaluation of `suffixOf`. -/
@[simp] lemma suffixOf_apply (a b : ℕ) (x : Fin (a + b) → Bool) (j : Fin b) :
    suffixOf a b x j = x ⟨a + j.1, by omega⟩ := rfl

/-- Concatenating `prefixOf` and `suffixOf` recovers the original sequence. -/
lemma appendSeq_prefix_suffix (a b : ℕ) (x : Fin (a + b) → Bool) :
    appendSeq (prefixOf a b x) (suffixOf a b x) = x := by
  ext i; rw [appendSeq_apply]; split_ifs
  · rfl
  · exact congrArg x (Fin.ext (by dsimp [suffixOf]; omega))

/-- Express a length-`n` sequence as `appendSeq` of two contiguous slices when `a + b = n`. -/
lemma appendSeq_split {a b n : ℕ} (hab : a + b = n) (z : Fin n → Bool) :
    z = fun i ↦ appendSeq (fun i : Fin a ↦ z ⟨i.1, by omega⟩)
      (fun j : Fin b ↦ z ⟨a + j.1, by omega⟩) (Fin.cast hab.symm i) := by
  subst hab; ext i; rw [appendSeq_apply]; dsimp only [Fin.cast]; split_ifs
  · rfl
  · exact congrArg z (Fin.ext (by dsimp; omega))

private lemma prefixOf_appendSeq {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    prefixOf a b (appendSeq u v) = u := by
  ext i; dsimp [prefixOf]; rw [appendSeq_apply, dite_eq_left i.2]

private lemma suffixOf_appendSeq {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    suffixOf a b (appendSeq u v) = v := by
  ext j; dsimp [suffixOf]; rw [appendSeq_apply, dite_eq_right (by dsimp; omega)]
  exact congrArg v (Fin.ext (by dsimp; omega))

private lemma appendSeq_snoc_cast {a b : ℕ} (y : Fin a → Bool) (z : Fin (b + 1) → Bool) :
    (fun i : Fin (a + b + 1) ↦ appendSeq y z (Fin.cast (Nat.add_assoc a b 1) i)) =
      snocSeq (appendSeq y (fun i : Fin b ↦ z i.castSucc)) (z (Fin.last b)) := by
  ext idx; simp only [appendSeq_apply, Fin.val_cast, snocSeq]
  split_ifs with h1 h2 h3
  all_goals first | rfl | exact congrArg z (Fin.ext (by dsimp; omega)) | omega

/-- Iterated `k`-context shift along a length-`n` Boolean block. -/
@[expose] def shiftContextN {k : ℕ} (ctx : Fin k → Bool) :
    (n : ℕ) → (Fin n → Bool) → Fin k → Bool
  | 0, _ => ctx
  | n + 1, z => shiftContextN (shiftContext ctx (z 0)) n (fun i : Fin n ↦ z i.succ)

/-- Base case of `shiftContextN` on an empty block. -/
@[simp] lemma shiftContextN_zero {k : ℕ} (ctx : Fin k → Bool) (z : Fin 0 → Bool) :
    shiftContextN ctx 0 z = ctx := rfl

/-- Step equation of `shiftContextN` after appending a bit on the right. -/
lemma shiftContextN_snoc {k : ℕ} (ctx : Fin k → Bool) :
    ∀ (n : ℕ) (z : Fin n → Bool) (b : Bool),
      shiftContextN ctx (n + 1) (snocSeq z b) = shiftContext (shiftContextN ctx n z) b
  | 0, z, b => by
    change shiftContextN (shiftContext ctx (snocSeq z b 0)) 0
      (fun i : Fin 0 ↦ snocSeq z b i.succ) = _
    rw [show snocSeq z b 0 = b by simp [snocSeq]]; rfl
  | n + 1, z, b => by
    change shiftContextN (shiftContext ctx (snocSeq z b 0)) (n + 1)
      (fun i : Fin (n + 1) ↦ snocSeq z b i.succ) = _
    rw [snocSeq_zero, snocSeq_tail, shiftContextN_snoc]; rfl

/-- Shifting `lastContext` along a suffix yields `lastContext` of the concatenated sequence. -/
lemma shiftContextN_lastContext {k t₀ : ℕ} (hkt₀ : k ≤ t₀) (y : Fin t₀ → Bool) :
    ∀ (n : ℕ) (z : Fin n → Bool),
      shiftContextN (lastContext k t₀ hkt₀ y) n z =
        lastContext k (t₀ + n) (by omega) (appendSeq y z)
  | 0, _ => by
    ext j; simp only [shiftContextN, lastContext_apply, appendSeq_apply]
    rw [dite_eq_left (by dsimp; omega)]; exact congrArg y (Fin.ext rfl)
  | n + 1, z => by
    have hsn := (snocSeq_castSucc_last z).symm
    rw [hsn, shiftContextN_snoc, shiftContextN_lastContext hkt₀ y n _]
    ext j; rw [shiftContext_apply, lastContext_apply]; split_ifs with hj
    · rw [lastContext_apply, appendSeq_apply, appendSeq_apply]
      by_cases h1 : t₀ + n - k + (j.1 + 1) < t₀
      · rw [dite_eq_left h1, dite_eq_left (by dsimp at h1 ⊢; omega)]
        exact congrArg y (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right h1, dite_eq_right (by dsimp at h1 ⊢; omega)]
        dsimp only [snocSeq]; rw [dite_eq_left (by omega)]
        exact congrArg z (Fin.ext (by dsimp; omega))
    · rw [appendSeq_apply, dite_eq_right (by dsimp; omega)]
      dsimp only [snocSeq]; rw [dite_eq_right (by omega)]

/-- Transport `shiftContextN` across a length equality. -/
lemma shiftContextN_cast {k a b : ℕ} (hab : a = b) (ctx : Fin k → Bool) (w : Fin b → Bool) :
    shiftContextN ctx a (fun i ↦ w (Fin.cast hab i)) = shiftContextN ctx b w := by
  subst hab; rfl

/-- Composition of `shiftContextN` over concatenated blocks. -/
lemma shiftContextN_add {k : ℕ} (ctx : Fin k → Bool) :
    ∀ (a b : ℕ) (y : Fin a → Bool) (z : Fin b → Bool),
      shiftContextN ctx (a + b) (appendSeq y z) = shiftContextN (shiftContextN ctx a y) b z
  | a, 0, y, z => by
    have hz : appendSeq y z = fun i : Fin (a + 0) ↦ y (Fin.cast (Nat.add_zero a) i) := by
      ext i; simp [appendSeq_apply]
    rw [hz, shiftContextN_cast]; rfl
  | a, b + 1, y, z => by
    have hsn := (snocSeq_castSucc_last z).symm
    rw [← shiftContextN_cast (Nat.add_assoc a b 1) ctx (appendSeq y z), appendSeq_snoc_cast,
      shiftContextN_snoc, shiftContextN_add ctx a b y _]
    conv_rhs => rw [hsn, shiftContextN_snoc]

private lemma shiftContextN_le_spec {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k) (ctx : Fin k → Bool) (w : Fin m → Bool) (j : Fin k),
      shiftContextN ctx m w j =
        if h : j.1 + m < k then ctx ⟨j.1 + m, h⟩ else w ⟨j.1 - (k - m), by omega⟩
  | 0, _, ctx, _, j => by
    change ctx j = _; rw [dite_eq_left (by omega)]; exact congrArg ctx (Fin.ext rfl)
  | m + 1, hm, ctx, w, j => by
    change shiftContextN (shiftContext ctx (w 0)) m (fun i ↦ w i.succ) j = _
    rw [shiftContextN_le_spec m (by omega) (shiftContext ctx (w 0)) _ j]
    by_cases h1 : j.1 + m < k <;> by_cases h2 : j.1 + (m + 1) < k
    · rw [dite_eq_left h1, dite_eq_left h2, shiftContext_apply, dite_eq_left (by dsimp; omega)]
      exact congrArg ctx (Fin.ext (by dsimp; omega))
    · rw [dite_eq_left h1, dite_eq_right h2, shiftContext_apply, dite_eq_right (by dsimp; omega)]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · omega
    · rw [dite_eq_right h1, dite_eq_right h2]
      exact congrArg w (Fin.ext (by dsimp; omega))

private lemma shiftContextN_self {k : ℕ} (ctx u : Fin k → Bool) : shiftContextN ctx k u = u := by
  ext j; rw [shiftContextN_le_spec k le_rfl ctx u j, dite_eq_right (by omega)]
  exact congrArg u (Fin.ext (by dsimp; omega))

/-- For any `k ≤ t`, shifting any initial context along `x : Fin t → Bool` yields `lastContext`. -/
lemma shiftContextN_ge {k t : ℕ} (hk : k ≤ t) (ctx : Fin k → Bool) (x : Fin t → Bool) :
    shiftContextN ctx t x = lastContext k t hk x := by
  have hx : x = fun i ↦ appendSeq (fun j : Fin (t - k) ↦ x ⟨j.1, by omega⟩)
      (lastContext k t hk x) (Fin.cast (Nat.sub_add_cancel hk).symm i) := by
    ext i; rw [appendSeq_apply]; split_ifs with hi
    · rfl
    · rw [lastContext_apply]
      exact congrArg x (Fin.ext (by simp only [Fin.val_cast] at hi ⊢; omega))
  conv_lhs => rw [hx, shiftContextN_cast (Nat.sub_add_cancel hk).symm]
  rw [shiftContextN_add, shiftContextN_self]

/-- Conditional transition probability weight of a length-`n` Boolean block starting from `ctx`. -/
noncomputable def blockWeightSeq {k : ℕ}
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (ctx : Fin k → Bool) :
    (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 1
  | n + 1, z =>
    boolWeight (P ctx 1) (z 0) *
      blockWeightSeq P (shiftContext ctx (z 0)) n (fun i : Fin n ↦ z i.succ)

private lemma blockWeightSeq_nonneg {k : ℕ} (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) :
    ∀ (n : ℕ) (ctx : Fin k → Bool) (z : Fin n → Bool), 0 ≤ blockWeightSeq P ctx n z
  | 0, _, _ => by simp [blockWeightSeq]
  | n + 1, _, _ => mul_nonneg (boolWeight_nonneg _ _) (blockWeightSeq_nonneg P n _ _)

private lemma blockWeightSeq_snoc {k : ℕ} (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) :
    ∀ (n : ℕ) (ctx : Fin k → Bool) (z : Fin n → Bool) (b : Bool),
      blockWeightSeq P ctx (n + 1) (snocSeq z b) =
        blockWeightSeq P ctx n z * boolWeight (P (shiftContextN ctx n z) 1) b
  | 0, ctx, z, b => by
    change boolWeight (P ctx 1) (snocSeq z b 0) * blockWeightSeq P _ 0 _ = _
    rw [show snocSeq z b 0 = b by simp [snocSeq]]; simp [blockWeightSeq, shiftContextN, mul_comm]
  | n + 1, ctx, z, b => by
    change boolWeight (P ctx 1) (snocSeq z b 0) *
      blockWeightSeq P (shiftContext ctx (snocSeq z b 0)) (n + 1)
        (fun i : Fin (n + 1) ↦ snocSeq z b i.succ) = _
    rw [snocSeq_zero, snocSeq_tail, blockWeightSeq_snoc P n (shiftContext ctx (z 0)) _ b,
      ← mul_assoc]; rfl

private lemma sum_blockWeightSeq_cons {k : ℕ} (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (ctx : Fin k → Bool) (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ z : Fin (n + 1) → Bool, blockWeightSeq P ctx (n + 1) z * f z =
      ∑ b : Bool, boolWeight (P ctx 1) b *
        ∑ z' : Fin n → Bool, blockWeightSeq P (shiftContext ctx b) n z' * f (consSeq b z') := by
  rw [← Equiv.sum_comp (consEquiv n).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  change (boolWeight (P ctx 1) b * blockWeightSeq P (shiftContext ctx b) n z') *
    f (consSeq b z') = _
  rw [mul_assoc]

private lemma sum_blockWeightSeq {k : ℕ} (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) :
    ∀ (n : ℕ) (ctx : Fin k → Bool), ∑ z : Fin n → Bool, blockWeightSeq P ctx n z = 1
  | 0, _ => by simp [blockWeightSeq]
  | n + 1, ctx => by
    have h1 := sum_blockWeightSeq_cons P ctx n (fun _ ↦ 1)
    simp_rw [mul_one, sum_blockWeightSeq P n _, mul_one, Fintype.sum_bool,
      add_comm (boolWeight _ true), boolWeight_sum] at h1
    exact h1

private lemma sum_blockWeightSeq_cast {k a b : ℕ} (hab : a = b)
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (ctx : Fin k → Bool)
    (f : (Fin a → Bool) → ℝ) :
    ∑ z : Fin a → Bool, blockWeightSeq P ctx a z * f z =
      ∑ z : Fin b → Bool, blockWeightSeq P ctx b z * f (fun i ↦ z (Fin.cast hab i)) := by
  subst hab; rfl

private lemma sum_blockWeightSeq_add {k : ℕ} (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) :
    ∀ (a b : ℕ) (ctx : Fin k → Bool) (f : (Fin (a + b) → Bool) → ℝ),
      ∑ x : Fin (a + b) → Bool, blockWeightSeq P ctx (a + b) x * f x =
        ∑ y : Fin a → Bool, blockWeightSeq P ctx a y *
          ∑ z : Fin b → Bool, blockWeightSeq P (shiftContextN ctx a y) b z * f (appendSeq y z)
  | 0, b, ctx, f => by
    rw [sum_blockWeightSeq_cast (Nat.zero_add b) P ctx,
      Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun y _ hy ↦ absurd (funext fun i ↦ Fin.elim0 i) hy)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [blockWeightSeq, shiftContextN, one_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have happ : appendSeq (Fin.elim0 : Fin 0 → Bool) z =
        fun i ↦ z (Fin.cast (Nat.zero_add b) i) := funext fun i ↦ by
      rw [appendSeq_apply, dite_eq_right (by omega)]; exact congrArg z (Fin.ext rfl)
    rw [happ]
  | a + 1, b, ctx, f => by
    rw [sum_blockWeightSeq_cast (Nat.succ_add a b) P ctx, sum_blockWeightSeq_cons P ctx (a + b),
      ← Equiv.sum_comp (consEquiv a).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    change _ = ∑ y' : Fin a → Bool, (boolWeight (P ctx 1) b₀ *
      blockWeightSeq P (shiftContext ctx b₀) a y') * _
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    rw [sum_blockWeightSeq_add P a b (shiftContext ctx b₀)]
    refine Finset.sum_congr rfl fun y' _ ↦ congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
    have happ : (fun i ↦ consSeq b₀ (appendSeq y' z) (Fin.cast (Nat.succ_add a b) i)) =
        appendSeq ((consEquiv a).symm (b₀, y')) z := by
      ext i; change consSeq b₀ (appendSeq y' z) (Fin.cast _ i) = appendSeq (consSeq b₀ y') z i
      simp only [consSeq, appendSeq_apply, Fin.val_cast]
      split_ifs <;> first | rfl | exact congrArg z (Fin.ext (by dsimp; omega)) | omega
    rw [happ]; rfl

private lemma sum_blockWeightSeq_mul_le {k r L : ℕ}
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (ctx : Fin k → Bool)
    (f : (Fin ((r + 1) * L) → Bool) → ℝ) (g : (Fin (r * L) → Bool) → ℝ)
    (h : (Fin k → Bool) → (Fin L → Bool) → ℝ) {b c : ℝ}
    (hsplit : ∀ y z₂, f (fun i ↦ appendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) =
      g y * h (shiftContextN ctx (r * L) y) z₂)
    (hg0 : ∀ y, 0 ≤ g y) (hg_le : ∑ y, blockWeightSeq P ctx (r * L) y * g y ≤ b)
    (hh_le : ∀ ctx', ∑ z₂, blockWeightSeq P ctx' L z₂ * h ctx' z₂ ≤ c) (hc0 : 0 ≤ c) :
    ∑ z, blockWeightSeq P ctx ((r + 1) * L) z * f z ≤ b * c := by
  rw [sum_blockWeightSeq_cast (Nat.succ_mul r L) P ctx, sum_blockWeightSeq_add]
  have hswap : ∀ y, ∑ z₂, blockWeightSeq P (shiftContextN ctx (r * L) y) L z₂ *
        f (fun i ↦ appendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) =
      g y * ∑ z₂, blockWeightSeq P (shiftContextN ctx (r * L) y) L z₂ *
        h (shiftContextN ctx (r * L) y) z₂ := fun y ↦ by
    simp_rw [Finset.mul_sum, hsplit y]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc _ = ∑ y, blockWeightSeq P ctx (r * L) y * (g y * ∑ z₂, blockWeightSeq P
            (shiftContextN ctx (r * L) y) L z₂ * h (shiftContextN ctx (r * L) y) z₂) :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hswap y]
    _ ≤ ∑ y, blockWeightSeq P ctx (r * L) y * (g y * c) := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh_le _) (hg0 y))
            (blockWeightSeq_nonneg P _ ctx y)
    _ = (∑ y, blockWeightSeq P ctx (r * L) y * g y) * c := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
    _ ≤ b * c := mul_le_mul_of_nonneg_right hg_le hc0

private lemma sum_blockWeightSeq_mul_ge {k r L : ℕ}
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (ctx : Fin k → Bool)
    (f : (Fin ((r + 1) * L) → Bool) → ℝ) (g : (Fin (r * L) → Bool) → ℝ)
    (h : (Fin k → Bool) → (Fin L → Bool) → ℝ) {b c : ℝ}
    (hsplit : ∀ y z₂, f (fun i ↦ appendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) =
      g y * h (shiftContextN ctx (r * L) y) z₂)
    (hg0 : ∀ y, 0 ≤ g y) (hg_ge : b ≤ ∑ y, blockWeightSeq P ctx (r * L) y * g y)
    (hh_ge : ∀ ctx', c ≤ ∑ z₂, blockWeightSeq P ctx' L z₂ * h ctx' z₂) (hc0 : 0 ≤ c) :
    b * c ≤ ∑ z, blockWeightSeq P ctx ((r + 1) * L) z * f z := by
  rw [sum_blockWeightSeq_cast (Nat.succ_mul r L) P ctx, sum_blockWeightSeq_add]
  have hswap : ∀ y, ∑ z₂, blockWeightSeq P (shiftContextN ctx (r * L) y) L z₂ *
        f (fun i ↦ appendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) =
      g y * ∑ z₂, blockWeightSeq P (shiftContextN ctx (r * L) y) L z₂ *
        h (shiftContextN ctx (r * L) y) z₂ := fun y ↦ by
    simp_rw [Finset.mul_sum, hsplit y]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc b * c ≤ (∑ y, blockWeightSeq P ctx (r * L) y * g y) * c :=
          mul_le_mul_of_nonneg_right hg_ge hc0
    _ = ∑ y, blockWeightSeq P ctx (r * L) y * (g y * c) := by
          simp_rw [Finset.sum_mul, mul_assoc]
    _ ≤ ∑ y, blockWeightSeq P ctx (r * L) y * (g y * ∑ z₂, blockWeightSeq P
            (shiftContextN ctx (r * L) y) L z₂ * h (shiftContextN ctx (r * L) y) z₂) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hh_ge _) (hg0 y)) (blockWeightSeq_nonneg P _ ctx y)
    _ = _ := Finset.sum_congr rfl fun y _ ↦ by rw [hswap y]

private lemma sum_blockWeightSeq_add_le {k r L : ℕ}
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (ctx : Fin k → Bool)
    (f : (Fin ((r + 1) * L) → Bool) → ℝ) (g : (Fin (r * L) → Bool) → ℝ)
    (h : (Fin k → Bool) → (Fin L → Bool) → ℝ) {b c : ℝ}
    (hsplit : ∀ y z₂, f (fun i ↦ appendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) ≤
      g y + h (shiftContextN ctx (r * L) y) z₂)
    (hg_le : ∑ y, blockWeightSeq P ctx (r * L) y * g y ≤ b)
    (hh_le : ∀ ctx', ∑ z₂, blockWeightSeq P ctx' L z₂ * h ctx' z₂ ≤ c) :
    ∑ z, blockWeightSeq P ctx ((r + 1) * L) z * f z ≤ b + c := by
  rw [sum_blockWeightSeq_cast (Nat.succ_mul r L) P ctx, sum_blockWeightSeq_add]
  have houter : ∀ y, ∑ z₂, blockWeightSeq P (shiftContextN ctx (r * L) y) L z₂ *
        f (fun i ↦ appendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) ≤ g y + c := fun y ↦ by
    calc _ ≤ ∑ z₂, blockWeightSeq P (shiftContextN ctx (r * L) y) L z₂ *
            (g y + h (shiftContextN ctx (r * L) y) z₂) := Finset.sum_le_sum fun z₂ _ ↦
              mul_le_mul_of_nonneg_left (hsplit y z₂) (blockWeightSeq_nonneg P _ _ z₂)
      _ = g y + ∑ z₂, blockWeightSeq P (shiftContextN ctx (r * L) y) L z₂ *
            h (shiftContextN ctx (r * L) y) z₂ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_blockWeightSeq, one_mul]
      _ ≤ g y + c := by linarith [hh_le (shiftContextN ctx (r * L) y)]
  calc _ ≤ ∑ y, blockWeightSeq P ctx (r * L) y * (g y + c) := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (houter y) (blockWeightSeq_nonneg P _ ctx y)
    _ = (∑ y, blockWeightSeq P ctx (r * L) y * g y) + c := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_blockWeightSeq, one_mul]
    _ ≤ b + c := by linarith

private lemma markovSeqWeight_snoc {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) (b : Bool) :
    markovSeqWeight k ν P (t + 1) (snocSeq y b) =
      markovSeqWeight k ν P t y * boolWeight (P (lastContext k t hkt y) 1) b := by
  rw [markovSeqWeight_ge hkt, markovSeqWeight_ge (by omega : k ≤ t + 1)]
  have hf : firstContext k (t + 1) (by omega) (snocSeq y b) = firstContext k t hkt y := by
    ext j; rw [firstContext_apply, firstContext_apply]; simp [snocSeq, show j.1 < t by omega]
  rw [hf]
  let e1 : Fin (t + 1 - k) ≃ Fin ((t - k) + 1) := finCongr (by omega)
  rw [← Equiv.prod_comp e1.symm, Fin.prod_univ_castSucc]
  have hhead : ∀ i : Fin (t - k),
      boolWeight (P (contextAt k (t + 1) (snocSeq y b) (k + (e1.symm i.castSucc).1)
        (by omega) (by omega)) 1) (snocSeq y b ⟨k + (e1.symm i.castSucc).1, by omega⟩) =
      boolWeight (P (contextAt k t y (k + i.1) (by omega) (by omega)) 1)
        (y ⟨k + i.1, by omega⟩) := fun i ↦ by
    have hi1 : (e1.symm i.castSucc).1 = i.1 := by simp [e1]
    have hctx : contextAt k (t + 1) (snocSeq y b) (k + (e1.symm i.castSucc).1)
        (by omega) (by omega) = contextAt k t y (k + i.1) (by omega) (by omega) := by
      ext j; rw [contextAt_apply, contextAt_apply]
      dsimp only [snocSeq]; rw [dite_eq_left (by omega)]
      exact congrArg y (Fin.ext (by dsimp; omega))
    have hbit : snocSeq y b ⟨k + (e1.symm i.castSucc).1, by omega⟩ = y ⟨k + i.1, by omega⟩ := by
      dsimp only [snocSeq]; rw [dite_eq_left (by omega)]
      exact congrArg y (Fin.ext (by dsimp; omega))
    rw [hctx, hbit]
  have hlast : boolWeight (P (contextAt k (t + 1) (snocSeq y b)
        (k + (e1.symm (Fin.last (t - k))).1) (by omega) (by omega)) 1)
        (snocSeq y b ⟨k + (e1.symm (Fin.last (t - k))).1, by omega⟩) =
      boolWeight (P (lastContext k t hkt y) 1) b := by
    have hil : (e1.symm (Fin.last (t - k))).1 = t - k := by simp [e1]
    have hctx : contextAt k (t + 1) (snocSeq y b) (k + (e1.symm (Fin.last (t - k))).1)
        (by omega) (by omega) = lastContext k t hkt y := by
      ext j; rw [contextAt_apply, lastContext_apply]
      dsimp only [snocSeq]; rw [dite_eq_left (by omega)]
      exact congrArg y (Fin.ext (by dsimp; omega))
    rw [hctx, show snocSeq y b ⟨k + (e1.symm (Fin.last (t - k))).1, by omega⟩ = b by
      dsimp only [snocSeq]; rw [dite_eq_right (by omega)]]
  rw [Finset.prod_congr rfl fun i _ ↦ hhead i, hlast]; ring

private lemma markovSeqWeight_cast' {k a b : ℕ} (hab : a = b) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (w : Fin b → Bool) :
    markovSeqWeight k ν P a (fun i ↦ w (Fin.cast hab i)) = markovSeqWeight k ν P b w := by
  subst hab; rfl

private lemma markovSeqWeight_append_block {k t₀ : ℕ} (hkt₀ : k ≤ t₀) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t₀ → Bool) :
    ∀ (n : ℕ) (z : Fin n → Bool),
      markovSeqWeight k ν P (t₀ + n) (appendSeq y z) =
        markovSeqWeight k ν P t₀ y * blockWeightSeq P (lastContext k t₀ hkt₀ y) n z
  | 0, z => by
    have hz : appendSeq y z = fun i : Fin (t₀ + 0) ↦ y (Fin.cast (Nat.add_zero t₀) i) := by
      ext i; simp [appendSeq_apply]
    rw [hz, markovSeqWeight_cast' (Nat.add_zero t₀) ν P y, blockWeightSeq, mul_one]
  | n + 1, z => by
    have hsn := (snocSeq_castSucc_last z).symm
    rw [← markovSeqWeight_cast' (Nat.add_assoc t₀ n 1) ν P (appendSeq y z), appendSeq_snoc_cast,
      markovSeqWeight_snoc (by omega : k ≤ t₀ + n),
      markovSeqWeight_append_block hkt₀ ν P y n (fun i : Fin n ↦ z i.castSucc)]
    conv_rhs => rw [hsn, blockWeightSeq_snoc]
    rw [shiftContextN_lastContext hkt₀ y n _, mul_assoc]

private lemma sum_markovSeqWeight_append {k t₀ : ℕ} (hkt₀ : k ≤ t₀) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (f : (Fin (t₀ + n) → Bool) → ℝ) :
    ∑ x : Fin (t₀ + n) → Bool, markovSeqWeight k ν P (t₀ + n) x * f x =
      ∑ y : Fin t₀ → Bool, markovSeqWeight k ν P t₀ y *
        ∑ z : Fin n → Bool, blockWeightSeq P (lastContext k t₀ hkt₀ y) n z * f (appendSeq y z) := by
  let e : (Fin (t₀ + n) → Bool) ≃ (Fin t₀ → Bool) × (Fin n → Bool) :=
    ⟨fun x ↦ (prefixOf t₀ n x, suffixOf t₀ n x), fun p ↦ appendSeq p.1 p.2,
      appendSeq_prefix_suffix t₀ n,
      fun p ↦ Prod.ext (prefixOf_appendSeq _ _) (suffixOf_appendSeq _ _)⟩
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change markovSeqWeight k ν P (t₀ + n) (appendSeq y z) * f (appendSeq y z) = _
  rw [markovSeqWeight_append_block hkt₀ ν P y n z, mul_assoc]

/-! ### First-visit probe automaton and single-block / streak probability bounds -/

/-- Three-state phase of the first-visit probe automaton for a target context `u`. -/
inductive ProbeState
  | waiting : ProbeState
  | saw1 : ProbeState
  | saw0 : ProbeState
  deriving DecidableEq

/-- Equivalence between `ProbeState` and `Fin 3`. -/
def probeStateEquiv : ProbeState ≃ Fin 3 where
  toFun | .waiting => 0 | .saw1 => 1 | .saw0 => 2
  invFun | 0 => .waiting | 1 => .saw1 | 2 => .saw0
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Single-bit transition of the first-visit probe automaton for context `u`. -/
@[expose] def probeStep {k : ℕ} (u : Fin k → Bool) (st : (Fin k → Bool) × ProbeState)
    (b : Bool) : (Fin k → Bool) × ProbeState :=
  let ph := match st.2 with
    | .waiting => if st.1 = u then (if b then .saw1 else .saw0) else .waiting
    | .saw1 => .saw1
    | .saw0 => .saw0
  (shiftContext st.1 b, ph)

/-- Run the first-visit probe automaton along a length-`n` Boolean block. -/
@[expose] def runProbe {k : ℕ} (u : Fin k → Bool) (st : (Fin k → Bool) × ProbeState) :
    (n : ℕ) → (Fin n → Bool) → (Fin k → Bool) × ProbeState
  | 0, _ => st
  | n + 1, z => runProbe u (probeStep u st (z 0)) n (fun i : Fin n ↦ z i.succ)

/-- Running `runProbe` on a single-bit block equals one `probeStep`. -/
lemma runProbe_one {k : ℕ} (u : Fin k → Bool) (st : (Fin k → Bool) × ProbeState)
    (z : Fin 1 → Bool) : runProbe u st 1 z = probeStep u st (z 0) := rfl

/-- The context coordinate of `runProbe` evolves by `shiftContextN`. -/
lemma runProbe_fst {k : ℕ} (u : Fin k → Bool) :
    ∀ (n : ℕ) (st : (Fin k → Bool) × ProbeState) (z : Fin n → Bool),
      (runProbe u st n z).1 = shiftContextN st.1 n z
  | 0, _, _ => rfl
  | n + 1, st, z => runProbe_fst u n (probeStep u st (z 0)) _

private lemma runProbe_saw1 {k : ℕ} (u : Fin k → Bool) :
    ∀ (n : ℕ) (ctx : Fin k → Bool) (z : Fin n → Bool), (runProbe u (ctx, .saw1) n z).2 = .saw1
  | 0, _, _ => rfl
  | n + 1, ctx, z => runProbe_saw1 u n (shiftContext ctx (z 0)) _

private lemma runProbe_saw0 {k : ℕ} (u : Fin k → Bool) :
    ∀ (n : ℕ) (ctx : Fin k → Bool) (z : Fin n → Bool), (runProbe u (ctx, .saw0) n z).2 = .saw0
  | 0, _, _ => rfl
  | n + 1, ctx, z => runProbe_saw0 u n (shiftContext ctx (z 0)) _

/-- Step equation of `runProbe` after appending a bit on the right. -/
lemma runProbe_snoc {k : ℕ} (u : Fin k → Bool) :
    ∀ (n : ℕ) (st : (Fin k → Bool) × ProbeState) (z : Fin n → Bool) (b : Bool),
      runProbe u st (n + 1) (snocSeq z b) = probeStep u (runProbe u st n z) b
  | 0, st, z, b => by
    change runProbe u (probeStep u st (snocSeq z b 0)) 0
      (fun i : Fin 0 ↦ snocSeq z b i.succ) = _
    rw [show snocSeq z b 0 = b by simp [snocSeq]]; rfl
  | n + 1, st, z, b => by
    change runProbe u (probeStep u st (snocSeq z b 0)) (n + 1)
      (fun i : Fin (n + 1) ↦ snocSeq z b i.succ) = _
    rw [snocSeq_zero, snocSeq_tail, runProbe_snoc u n (probeStep u st (z 0)) _ b]; rfl

private lemma runProbe_cast {k n m : ℕ} (hnm : n = m) (u : Fin k → Bool)
    (st : (Fin k → Bool) × ProbeState) (w : Fin m → Bool) :
    runProbe u st n (fun i ↦ w (Fin.cast hnm i)) = runProbe u st m w := by
  subst hnm; rfl

/-- Composition of `runProbe` over concatenated blocks. -/
lemma runProbe_add {k : ℕ} (u : Fin k → Bool) :
    ∀ (a b : ℕ) (st : (Fin k → Bool) × ProbeState) (y : Fin a → Bool) (z : Fin b → Bool),
      runProbe u st (a + b) (appendSeq y z) = runProbe u (runProbe u st a y) b z
  | a, 0, st, y, z => by
    have hz : appendSeq y z = fun i : Fin (a + 0) ↦ y (Fin.cast (Nat.add_zero a) i) := by
      ext i; simp [appendSeq_apply]
    rw [hz, runProbe_cast (Nat.add_zero a) u st y]; rfl
  | a, b + 1, st, y, z => by
    have hsn := (snocSeq_castSucc_last z).symm
    rw [← runProbe_cast (Nat.add_assoc a b 1) u st (appendSeq y z), appendSeq_snoc_cast,
      runProbe_snoc, runProbe_add u a b st y _]
    conv_rhs => rw [hsn, runProbe_snoc]

/-- Split a `runProbe` execution along any length decomposition `a + b = n`. -/
lemma runProbe_cast_add {k : ℕ} (u : Fin k → Bool) (st : (Fin k → Bool) × ProbeState)
    {a b n : ℕ} (hab : a + b = n) (z : Fin n → Bool) :
    runProbe u st n z =
      runProbe u (runProbe u st a (fun i ↦ z ⟨i.1, by omega⟩)) b
        (fun j ↦ z ⟨a + j.1, by omega⟩) := by
  subst hab
  have h := runProbe_add u a b st (fun i : Fin a ↦ z ⟨i.1, by omega⟩)
    (fun j : Fin b ↦ z ⟨a + j.1, by omega⟩)
  rw [show appendSeq (fun i : Fin a ↦ z ⟨i.1, by omega⟩) (fun j : Fin b ↦ z ⟨a + j.1, by omega⟩) =
    z from appendSeq_prefix_suffix a b z] at h
  exact h

private lemma sum_runProbe_saw1 {k : ℕ} (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (hP : ∀ v, P v 1 ∈ Set.Icc 0 1) (u : Fin k → Bool) :
    ∀ (n : ℕ) (ctx : Fin k → Bool),
      ∑ z : Fin n → Bool, blockWeightSeq P ctx n z *
          (if (runProbe u (ctx, .waiting) n z).2 = .saw1 then (1 : ℝ) else 0) =
        P u 1 * ∑ z : Fin n → Bool, blockWeightSeq P ctx n z *
          (if (runProbe u (ctx, .waiting) n z).2 ≠ .waiting then (1 : ℝ) else 0)
  | 0, _ => by simp [runProbe]
  | n + 1, ctx => by
    rw [sum_blockWeightSeq_cons, sum_blockWeightSeq_cons]
    have hstep : ∀ b (z' : Fin n → Bool), runProbe u (ctx, .waiting) (n + 1) (consSeq b z') =
        runProbe u (probeStep u (ctx, .waiting) b) n z' := fun _ _ ↦ rfl
    simp_rw [hstep]
    by_cases hcu : ctx = u
    · subst hcu
      have hbw_t : boolWeight (P ctx 1) true = P ctx 1 := by
        rw [boolWeight_eq_of_mem_Icc (hP ctx)]; simp
      have hbw_f : boolWeight (P ctx 1) false = 1 - P ctx 1 := by
        rw [boolWeight_eq_of_mem_Icc (hP ctx)]; simp
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp_rw [show probeStep ctx (ctx, .waiting) false = (shiftContext ctx false, .saw0) by
          simp [probeStep],
        show probeStep ctx (ctx, .waiting) true = (shiftContext ctx true, .saw1) by
          simp [probeStep],
        runProbe_saw0, runProbe_saw1]
      simp [sum_blockWeightSeq, hbw_t, hbw_f]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hp : probeStep u (ctx, .waiting) b = (shiftContext ctx b, .waiting) := by
        simp [probeStep, hcu]
      simp_rw [hp, sum_runProbe_saw1 P hP u n (shiftContext ctx b)]; ring

private lemma sum_runProbe_saw1_le {k : ℕ} (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (hP : ∀ v, P v 1 ∈ Set.Icc 0 1) (u : Fin k → Bool) (n : ℕ) (ctx : Fin k → Bool) :
    ∑ z : Fin n → Bool, blockWeightSeq P ctx n z *
        (if (runProbe u (ctx, .waiting) n z).2 = .saw1 then (1 : ℝ) else 0) ≤ P u 1 := by
  rw [sum_runProbe_saw1 P hP u n ctx]
  have hle : ∑ z : Fin n → Bool, blockWeightSeq P ctx n z *
      (if (runProbe u (ctx, .waiting) n z).2 ≠ .waiting then (1 : ℝ) else 0) ≤ 1 := by
    calc _ ≤ ∑ z : Fin n → Bool, blockWeightSeq P ctx n z := Finset.sum_le_sum fun z _ ↦ by
          split_ifs
          · exact le_of_eq (mul_one _)
          · rw [mul_zero]; exact blockWeightSeq_nonneg P n ctx z
      _ = 1 := sum_blockWeightSeq P n ctx
  exact (mul_le_mul_of_nonneg_left hle (hP u).1).trans_eq (mul_one _)

private lemma blockWeightSeq_ge_pow {k : ℕ} {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hP : ∀ v, P v 1 ∈ Set.Icc c (1 - c)) :
    ∀ (n : ℕ) (ctx : Fin k → Bool) (z : Fin n → Bool), c ^ n ≤ blockWeightSeq P ctx n z
  | 0, _, _ => by simp [blockWeightSeq]
  | n + 1, ctx, z => by
    have hbw : c ≤ boolWeight (P ctx 1) (z 0) := by
      rw [boolWeight_eq_of_mem_Icc ⟨hc0.trans (hP ctx).1, (hP ctx).2.trans (by linarith)⟩]
      cases z 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [(hP ctx).1, (hP ctx).2]
    change c ^ (n + 1) ≤ boolWeight (P ctx 1) (z 0) * blockWeightSeq P _ n _
    rw [pow_succ']
    exact mul_le_mul hbw (blockWeightSeq_ge_pow hc0 hc1 hP n _ _) (pow_nonneg hc0 n)
      (boolWeight_nonneg _ _)

private lemma sum_runProbe_waiting_step_le {k : ℕ} {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hP : ∀ v, P v 1 ∈ Set.Icc c (1 - c))
    (u ctx : Fin k → Bool) :
    ∑ z : Fin (k + 1) → Bool, blockWeightSeq P ctx (k + 1) z *
        (if (runProbe u (ctx, .waiting) (k + 1) z).2 = .waiting then (1 : ℝ) else 0) ≤
      1 - c ^ (k + 1) := by
  let zStar : Fin (k + 1) → Bool := appendSeq u (fun _ : Fin 1 ↦ true)
  have hz_not : (runProbe u (ctx, .waiting) (k + 1) zStar).2 ≠ .waiting := by
    dsimp [zStar]; rw [runProbe_add]
    have h1 : (runProbe u (ctx, .waiting) k u).1 = u := by rw [runProbe_fst, shiftContextN_self]
    let st1 := runProbe u (ctx, .waiting) k u
    change (probeStep u st1 true).2 ≠ .waiting
    dsimp [probeStep]; cases hph : st1.2 <;> simp [show st1.1 = u from h1]
  have hwt : c ^ (k + 1) ≤ blockWeightSeq P ctx (k + 1) zStar :=
    blockWeightSeq_ge_pow hc0 hc1 hP (k + 1) ctx zStar
  calc _ ≤ ∑ z : Fin (k + 1) → Bool, (blockWeightSeq P ctx (k + 1) z -
          if z = zStar then blockWeightSeq P ctx (k + 1) zStar else 0) :=
        Finset.sum_le_sum fun z _ ↦ by
          by_cases hz : z = zStar
          · subst hz; simp [hz_not]
          · simp only [hz, ↓reduceIte, sub_zero]; split_ifs
            · exact le_of_eq (mul_one _)
            · rw [mul_zero]; exact blockWeightSeq_nonneg P _ ctx z
    _ = 1 - blockWeightSeq P ctx (k + 1) zStar := by
        rw [Finset.sum_sub_distrib, sum_blockWeightSeq, Finset.sum_ite_eq']; simp
    _ ≤ 1 - c ^ (k + 1) := by linarith

private lemma sum_runProbe_waiting_le {k : ℕ} {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hP : ∀ v, P v 1 ∈ Set.Icc c (1 - c))
    (u : Fin k → Bool) :
    ∀ (M : ℕ) (ctx : Fin k → Bool),
      ∑ z : Fin (M * (k + 1)) → Bool, blockWeightSeq P ctx (M * (k + 1)) z *
          (if (runProbe u (ctx, .waiting) (M * (k + 1)) z).2 = .waiting then (1 : ℝ) else 0) ≤
        (1 - c ^ (k + 1)) ^ M
  | 0, ctx => by
    simp only [pow_zero]
    calc _ ≤ ∑ z : Fin (0 * (k + 1)) → Bool, blockWeightSeq P ctx (0 * (k + 1)) z :=
          Finset.sum_le_sum fun z _ ↦ by
            split_ifs
            · exact le_of_eq (mul_one _)
            · rw [mul_zero]; exact blockWeightSeq_nonneg P _ ctx z
      _ = 1 := sum_blockWeightSeq P _ ctx
  | M + 1, ctx => by
    have hc_le1 : c ^ (k + 1) ≤ 1 := pow_le_one₀ hc0 (by linarith)
    rw [pow_succ]
    refine sum_blockWeightSeq_mul_le P ctx _ _ _ (fun y z₂ ↦ ?_)
      (fun _ ↦ by split_ifs <;> norm_num) (sum_runProbe_waiting_le hc0 hc1 hP u M ctx)
      (fun ctx' ↦ sum_runProbe_waiting_step_le hc0 hc1 hP u ctx') (by linarith)
    rw [runProbe_cast (Nat.succ_mul M (k + 1)) u (ctx, .waiting) (appendSeq y z₂), runProbe_add]
    have hfst := runProbe_fst u (M * (k + 1)) (ctx, .waiting) y
    cases hph : (runProbe u (ctx, .waiting) (M * (k + 1)) y).2
    · rw [show runProbe u (ctx, .waiting) (M * (k + 1)) y =
        (shiftContextN ctx (M * (k + 1)) y, .waiting) from Prod.ext hfst hph]; simp
    · rw [show runProbe u (ctx, .waiting) (M * (k + 1)) y =
        (shiftContextN ctx (M * (k + 1)) y, .saw1) from Prod.ext hfst hph, runProbe_saw1]; norm_num
    · rw [show runProbe u (ctx, .waiting) (M * (k + 1)) y =
        (shiftContextN ctx (M * (k + 1)) y, .saw0) from Prod.ext hfst hph, runProbe_saw0]; norm_num

private lemma sum_runProbe_saw1_ge {k : ℕ} {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hP : ∀ v, P v 1 ∈ Set.Icc c (1 - c))
    (u : Fin k → Bool) (M : ℕ) (ctx : Fin k → Bool) :
    P u 1 * (1 - (1 - c ^ (k + 1)) ^ M) ≤
      ∑ z : Fin (M * (k + 1)) → Bool, blockWeightSeq P ctx (M * (k + 1)) z *
        (if (runProbe u (ctx, .waiting) (M * (k + 1)) z).2 = .saw1 then (1 : ℝ) else 0) := by
  have hP01 : ∀ v, P v 1 ∈ Set.Icc 0 1 := fun v ↦ ⟨hc0.trans (hP v).1, (hP v).2.trans (by linarith)⟩
  rw [sum_runProbe_saw1 P hP01 u (M * (k + 1)) ctx]
  have hrew : ∀ z : Fin (M * (k + 1)) → Bool,
      blockWeightSeq P ctx (M * (k + 1)) z *
          (if (runProbe u (ctx, .waiting) (M * (k + 1)) z).2 ≠ .waiting then (1 : ℝ) else 0) =
        blockWeightSeq P ctx (M * (k + 1)) z - blockWeightSeq P ctx (M * (k + 1)) z *
          (if (runProbe u (ctx, .waiting) (M * (k + 1)) z).2 = .waiting then (1 : ℝ) else 0) :=
    fun z ↦ by by_cases h : (runProbe u (ctx, .waiting) (M * (k + 1)) z).2 = .waiting <;> simp [h]
  simp_rw [hrew, Finset.sum_sub_distrib, sum_blockWeightSeq]
  exact mul_le_mul_of_nonneg_left (by linarith [sum_runProbe_waiting_le hc0 hc1 hP u M ctx])
    (hP01 u).1

/-! ### Trial streaks and subblock `markovSeqPMF` concentration -/

private lemma sum_markovSeqWeight_cast {k a b : ℕ} (hab : a = b) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (f : (Fin a → Bool) → ℝ) :
    ∑ x : Fin a → Bool, markovSeqWeight k ν P a x * f x =
      ∑ x : Fin b → Bool, markovSeqWeight k ν P b x * f (fun i ↦ x (Fin.cast hab i)) := by
  subst hab; rfl

/-- Extract the first `r` blocks of length `L` from a block of length `(r + 1) * L`. -/
@[expose] def mulPrefix {r L : ℕ} (z : Fin ((r + 1) * L) → Bool) : Fin (r * L) → Bool :=
  fun i ↦ z ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [Nat.succ_mul]; omega)⟩

/-- Extract the final block of length `L` from a block of length `(r + 1) * L`. -/
@[expose] def mulSuffix {r L : ℕ} (z : Fin ((r + 1) * L) → Bool) : Fin L → Bool :=
  fun j ↦ z ⟨r * L + j.1, by rw [Nat.succ_mul]; omega⟩

/-- Pointwise evaluation of `mulPrefix`. -/
@[simp] lemma mulPrefix_apply {r L : ℕ} (z : Fin ((r + 1) * L) → Bool) (i : Fin (r * L)) :
    mulPrefix z i = z ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [Nat.succ_mul]; omega)⟩ := rfl

/-- Pointwise evaluation of `mulSuffix`. -/
@[simp] lemma mulSuffix_apply {r L : ℕ} (z : Fin ((r + 1) * L) → Bool) (j : Fin L) :
    mulSuffix z j = z ⟨r * L + j.1, by rw [Nat.succ_mul]; omega⟩ := rfl

private lemma mulPrefix_appendSeq {r L : ℕ} (y : Fin (r * L) → Bool) (z₂ : Fin L → Bool) :
    mulPrefix (fun i : Fin ((r + 1) * L) ↦ appendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) = y := by
  ext i; dsimp [mulPrefix]; rw [appendSeq_apply, dite_eq_left i.2]

private lemma mulSuffix_appendSeq {r L : ℕ} (y : Fin (r * L) → Bool) (z₂ : Fin L → Bool) :
    mulSuffix (fun i : Fin ((r + 1) * L) ↦
      appendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) = z₂ := by
  ext j; dsimp [mulSuffix]; rw [appendSeq_apply, dite_eq_right (by dsimp; omega)]
  exact congrArg z₂ (Fin.ext (by dsimp; omega))

/-- Boolean indicator that all `r` consecutive length-`wLen` probes for `u` observe `.saw1`. -/
@[expose] def trialAllSaw1 {k : ℕ} (u : Fin k → Bool) (wLen : ℕ) (ctx : Fin k → Bool) :
    (r : ℕ) → (Fin (r * wLen) → Bool) → Bool
  | 0, _ => true
  | r + 1, z =>
    trialAllSaw1 u wLen ctx r (mulPrefix z) &&
      decide ((runProbe u (shiftContextN ctx (r * wLen) (mulPrefix z), .waiting) wLen
        (mulSuffix z)).2 = .saw1)

/-- Base case of `trialAllSaw1` for `r = 0`. -/
@[simp] lemma trialAllSaw1_zero {k : ℕ} (u : Fin k → Bool) (wLen : ℕ) (ctx : Fin k → Bool)
    (z : Fin (0 * wLen) → Bool) : trialAllSaw1 u wLen ctx 0 z = true := rfl

/-- Recursive step equation of `trialAllSaw1`. -/
lemma trialAllSaw1_succ {k : ℕ} (u : Fin k → Bool) (wLen : ℕ) (ctx : Fin k → Bool)
    (r : ℕ) (z : Fin ((r + 1) * wLen) → Bool) :
    trialAllSaw1 u wLen ctx (r + 1) z =
      (trialAllSaw1 u wLen ctx r (mulPrefix z) &&
        decide ((runProbe u (shiftContextN ctx (r * wLen) (mulPrefix z), .waiting) wLen
          (mulSuffix z)).2 = .saw1)) := rfl

/-- Transport `trialAllSaw1` across an equality of block counts. -/
lemma trialAllSaw1_cast {k wLen a b : ℕ} (hab : a = b) (u ctx : Fin k → Bool)
    (z : Fin (a * wLen) → Bool) :
    trialAllSaw1 u wLen ctx a z =
      trialAllSaw1 u wLen ctx b (fun i ↦ z (Fin.cast (congrArg (· * wLen) hab.symm) i)) := by
  subst hab; rfl

/-- Indicator that at least one of `N` consecutive `m`-block trials passes `trialAllSaw1`. -/
@[expose] def anyTrialPasses {k : ℕ} (u : Fin k → Bool) (m wLen : ℕ) (ctx : Fin k → Bool) :
    (N : ℕ) → (Fin (N * (m * wLen)) → Bool) → Bool
  | 0, _ => false
  | N + 1, z =>
    anyTrialPasses u m wLen ctx N (mulPrefix z) ||
      trialAllSaw1 u wLen (shiftContextN ctx (N * (m * wLen)) (mulPrefix z)) m (mulSuffix z)

/-- Base case of `anyTrialPasses` for `N = 0`. -/
@[simp] lemma anyTrialPasses_zero {k : ℕ} (u : Fin k → Bool) (m wLen : ℕ) (ctx : Fin k → Bool)
    (z : Fin (0 * (m * wLen)) → Bool) : anyTrialPasses u m wLen ctx 0 z = false := rfl

/-- Recursive step equation of `anyTrialPasses`. -/
lemma anyTrialPasses_succ {k : ℕ} (u : Fin k → Bool) (m wLen : ℕ) (ctx : Fin k → Bool)
    (N : ℕ) (z : Fin ((N + 1) * (m * wLen)) → Bool) :
    anyTrialPasses u m wLen ctx (N + 1) z =
      (anyTrialPasses u m wLen ctx N (mulPrefix z) ||
        trialAllSaw1 u wLen (shiftContextN ctx (N * (m * wLen)) (mulPrefix z)) m
          (mulSuffix z)) := rfl

private lemma trialAllSaw1_appendSeq {k r wLen : ℕ} (u : Fin k → Bool) (ctx : Fin k → Bool)
    (y : Fin (r * wLen) → Bool) (z₂ : Fin wLen → Bool) :
    trialAllSaw1 u wLen ctx (r + 1)
        (fun i ↦ appendSeq y z₂ (Fin.cast (Nat.succ_mul r wLen) i)) =
      (trialAllSaw1 u wLen ctx r y &&
        decide ((runProbe u (shiftContextN ctx (r * wLen) y, .waiting) wLen z₂).2 = .saw1)) := by
  dsimp [trialAllSaw1]; rw [mulPrefix_appendSeq, mulSuffix_appendSeq]

private lemma anyTrialPasses_appendSeq {k N m wLen : ℕ} (u : Fin k → Bool) (ctx : Fin k → Bool)
    (y : Fin (N * (m * wLen)) → Bool) (z₂ : Fin (m * wLen) → Bool) :
    anyTrialPasses u m wLen ctx (N + 1)
        (fun i ↦ appendSeq y z₂ (Fin.cast (Nat.succ_mul N (m * wLen)) i)) =
      (anyTrialPasses u m wLen ctx N y ||
        trialAllSaw1 u wLen (shiftContextN ctx (N * (m * wLen)) y) m z₂) := by
  dsimp [anyTrialPasses]; rw [mulPrefix_appendSeq, mulSuffix_appendSeq]

private lemma sum_trialAllSaw1_le {k : ℕ} (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (hP : ∀ v, P v 1 ∈ Set.Icc 0 1) (u : Fin k → Bool) (wLen : ℕ) :
    ∀ (r : ℕ) (ctx : Fin k → Bool),
      ∑ z : Fin (r * wLen) → Bool, blockWeightSeq P ctx (r * wLen) z *
          (if trialAllSaw1 u wLen ctx r z = true then (1 : ℝ) else 0) ≤ (P u 1) ^ r
  | 0, _ => by simp [trialAllSaw1, sum_blockWeightSeq]
  | r + 1, ctx => by
    rw [pow_succ]
    refine sum_blockWeightSeq_mul_le P ctx _ _ _ (fun y z₂ ↦ ?_)
      (fun _ ↦ by split_ifs <;> norm_num) (sum_trialAllSaw1_le P hP u wLen r ctx)
      (fun ctx' ↦ sum_runProbe_saw1_le P hP u wLen ctx') (hP u).1
    rw [trialAllSaw1_appendSeq]
    cases trialAllSaw1 u wLen ctx r y <;> by_cases hd :
      (runProbe u (shiftContextN ctx (r * wLen) y, .waiting) wLen z₂).2 = .saw1 <;> simp [hd]

private lemma sum_trialAllSaw1_ge {k : ℕ} {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hP : ∀ v, P v 1 ∈ Set.Icc c (1 - c))
    (u : Fin k → Bool) (M : ℕ) :
    ∀ (r : ℕ) (ctx : Fin k → Bool),
      (P u 1 * (1 - (1 - c ^ (k + 1)) ^ M)) ^ r ≤
        ∑ z : Fin (r * (M * (k + 1))) → Bool, blockWeightSeq P ctx (r * (M * (k + 1))) z *
          (if trialAllSaw1 u (M * (k + 1)) ctx r z = true then (1 : ℝ) else 0)
  | 0, _ => by simp [trialAllSaw1, sum_blockWeightSeq]
  | r + 1, ctx => by
    have hc_le1 : c ^ (k + 1) ≤ 1 := pow_le_one₀ hc0 (by linarith)
    have hq_le1 : (1 - c ^ (k + 1)) ^ M ≤ 1 :=
      pow_le_one₀ (by linarith) (sub_le_self _ (pow_nonneg hc0 _))
    have hstep_nn : 0 ≤ P u 1 * (1 - (1 - c ^ (k + 1)) ^ M) :=
      mul_nonneg (hc0.trans (hP u).1) (by linarith)
    rw [pow_succ]
    refine sum_blockWeightSeq_mul_ge P ctx _ _ _ (fun y z₂ ↦ ?_)
      (fun _ ↦ by split_ifs <;> norm_num) (sum_trialAllSaw1_ge hc0 hc1 hP u M r ctx)
      (fun ctx' ↦ sum_runProbe_saw1_ge hc0 hc1 hP u M ctx') hstep_nn
    rw [trialAllSaw1_appendSeq]
    cases trialAllSaw1 u (M * (k + 1)) ctx r y <;> by_cases hd :
      (runProbe u (shiftContextN ctx (r * (M * (k + 1))) y, .waiting)
        (M * (k + 1)) z₂).2 = .saw1 <;> simp [hd]

/-- Union bound for `anyTrialPasses` across `N` trials from any starting context `ctx`. -/
lemma sum_anyTrialPasses_le {k : ℕ} (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (hP : ∀ v, P v 1 ∈ Set.Icc 0 1) (u : Fin k → Bool) (m wLen : ℕ) :
    ∀ (N : ℕ) (ctx : Fin k → Bool),
      ∑ z : Fin (N * (m * wLen)) → Bool, blockWeightSeq P ctx (N * (m * wLen)) z *
          (if anyTrialPasses u m wLen ctx N z = true then (1 : ℝ) else 0) ≤
        (N : ℝ) * (P u 1) ^ m
  | 0, _ => by simp [anyTrialPasses]
  | N + 1, ctx => by
    have hle := sum_blockWeightSeq_add_le P ctx
      (fun z ↦ if anyTrialPasses u m wLen ctx (N + 1) z = true then (1 : ℝ) else 0)
      (fun y : Fin (N * (m * wLen)) → Bool ↦
        if anyTrialPasses u m wLen ctx N y = true then (1 : ℝ) else 0)
      (fun ctx' z₂ ↦ if trialAllSaw1 u wLen ctx' m z₂ = true then (1 : ℝ) else 0)
      (fun y z₂ ↦ by
        rw [anyTrialPasses_appendSeq]
        cases anyTrialPasses u m wLen ctx N y <;>
          cases trialAllSaw1 u wLen (shiftContextN ctx _ y) m z₂ <;> norm_num)
      (sum_anyTrialPasses_le P hP u m wLen N ctx)
      (fun ctx' ↦ sum_trialAllSaw1_le P hP u wLen m ctx')
    exact hle.trans_eq (by push_cast; ring)

/-- Upper bound on the failure probability that none of `N` consecutive trials passes. -/
lemma sum_not_anyTrialPasses_le {k : ℕ} {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hP : ∀ v, P v 1 ∈ Set.Icc c (1 - c))
    (u : Fin k → Bool) (m M : ℕ) :
    ∀ (N : ℕ) (ctx : Fin k → Bool),
      ∑ z : Fin (N * (m * (M * (k + 1)))) → Bool,
          blockWeightSeq P ctx (N * (m * (M * (k + 1)))) z *
            (if anyTrialPasses u m (M * (k + 1)) ctx N z = false then (1 : ℝ) else 0) ≤
        (1 - (P u 1 * (1 - (1 - c ^ (k + 1)) ^ M)) ^ m) ^ N
  | 0, _ => by simp [anyTrialPasses, sum_blockWeightSeq]
  | N + 1, ctx => by
    have hc_le1 : c ^ (k + 1) ≤ 1 := pow_le_one₀ hc0 (by linarith)
    have hq_base : 0 ≤ 1 - c ^ (k + 1) := by linarith
    have hq_nn : 0 ≤ (1 - c ^ (k + 1)) ^ M := pow_nonneg hq_base M
    have hq_le1 : (1 - c ^ (k + 1)) ^ M ≤ 1 :=
      pow_le_one₀ hq_base (sub_le_self _ (pow_nonneg hc0 _))
    have hbase_nn : 0 ≤ P u 1 * (1 - (1 - c ^ (k + 1)) ^ M) :=
      mul_nonneg (hc0.trans (hP u).1) (by linarith)
    have hbase_le1 : P u 1 * (1 - (1 - c ^ (k + 1)) ^ M) ≤ 1 :=
      (mul_le_mul ((hP u).2.trans (by linarith)) (by linarith) (by linarith) zero_le_one).trans_eq
        (one_mul 1)
    rw [pow_succ]
    refine sum_blockWeightSeq_mul_le P ctx _ _
      (fun ctx' z₂ ↦ if trialAllSaw1 u (M * (k + 1)) ctx' m z₂ = false then (1 : ℝ) else 0)
      (fun y z₂ ↦ by
        rw [anyTrialPasses_appendSeq]
        cases anyTrialPasses u m (M * (k + 1)) ctx N y <;>
          cases trialAllSaw1 u (M * (k + 1)) (shiftContextN ctx _ y) m z₂ <;> norm_num)
      (fun _ ↦ by split_ifs <;> norm_num) (sum_not_anyTrialPasses_le hc0 hc1 hP u m M N ctx)
      (fun ctx' ↦ by
        have hrew : ∀ z₂ : Fin (m * (M * (k + 1))) → Bool,
            blockWeightSeq P ctx' (m * (M * (k + 1))) z₂ *
                (if trialAllSaw1 u (M * (k + 1)) ctx' m z₂ = false then (1 : ℝ) else 0) =
              blockWeightSeq P ctx' (m * (M * (k + 1))) z₂ -
                blockWeightSeq P ctx' (m * (M * (k + 1))) z₂ *
                  (if trialAllSaw1 u (M * (k + 1)) ctx' m z₂ = true then (1 : ℝ) else 0) :=
          fun z₂ ↦ by cases trialAllSaw1 u (M * (k + 1)) ctx' m z₂ <;> simp
        simp_rw [hrew, Finset.sum_sub_distrib, sum_blockWeightSeq]
        linarith [sum_trialAllSaw1_ge hc0 hc1 hP u M m ctx'])
      (by linarith [pow_le_one₀ (n := m) hbase_nn hbase_le1])

private lemma markovSeqPMF_toMeasure_apply' (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (s : Set (Fin t → Bool)) :
    (markovSeqPMF k ν P t).toMeasure s =
      ENNReal.ofReal (∑ y : Fin t → Bool, s.indicator (markovSeqWeight k ν P t) y) := by
  rw [PMF.toMeasure_apply_fintype]
  have hsum : ∑ y : Fin t → Bool, s.indicator (markovSeqPMF k ν P t) y =
      ∑ y : Fin t → Bool, ENNReal.ofReal (s.indicator (markovSeqWeight k ν P t) y) :=
    Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ s <;> simp [hy, markovSeqPMF_apply]
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
    Set.indicator_nonneg (fun _ _ ↦ markovSeqWeight_nonneg _ _ _ _ _) y)]

/-- Prefix marginalization of `markovSeqPMF` from length `b` down to length `a ≥ k`. -/
lemma markovSeqPMF_prefix_eq {k a b : ℕ} (hka : k ≤ a) (hab : a ≤ b)
    (ν : PMF (Fin k → Bool)) (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (s : Set (Fin a → Bool)) :
    (markovSeqPMF k ν P b).toMeasure
        {x : Fin b → Bool | (fun i : Fin a ↦ x ⟨i.1, lt_of_lt_of_le i.2 hab⟩) ∈ s} =
      (markovSeqPMF k ν P a).toMeasure s := by
  classical
  rw [markovSeqPMF_toMeasure_apply', markovSeqPMF_toMeasure_apply']; congr 1
  simp_rw [Set.indicator_apply]
  have hrew : ∀ (n : ℕ) (u : Set (Fin n → Bool)) (x : Fin n → Bool),
      (if x ∈ u then markovSeqWeight k ν P n x else 0) =
        markovSeqWeight k ν P n x * (if x ∈ u then (1 : ℝ) else 0) :=
    fun _ _ _ ↦ by split_ifs <;> ring
  simp_rw [hrew b, hrew a]
  have hba : a + (b - a) = b := Nat.add_sub_of_le hab
  rw [sum_markovSeqWeight_cast hba.symm ν P, sum_markovSeqWeight_append hka ν P (b - a)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hp : ∀ z : Fin (b - a) → Bool,
      (fun i : Fin a ↦ appendSeq y z (Fin.cast hba.symm ⟨i.1, lt_of_lt_of_le i.2 hab⟩)) = y :=
    fun z ↦ funext fun i ↦ by
      rw [appendSeq_apply, dite_eq_left (by simp only [Fin.val_cast]; exact i.2)]
      exact congrArg y (Fin.ext rfl)
  simp_rw [Set.mem_ofPred_eq, hp, ← Finset.sum_mul, sum_blockWeightSeq, one_mul]

/-- Subblock concentration bound lifting a uniform conditional block bound to `markovSeqPMF`. -/
lemma markovSeqPMF_subblock_le {k a L t_end : ℕ} (hka : k ≤ a) (hat : a + L ≤ t_end)
    (ν : PMF (Fin k → Bool)) (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (E : (Fin k → Bool) → (Fin L → Bool) → Bool) {B_val : ℝ}
    (hbound : ∀ ctx : Fin k → Bool,
      ∑ z : Fin L → Bool, blockWeightSeq P ctx L z * (if E ctx z = true then (1 : ℝ) else 0) ≤
        B_val) :
    (markovSeqPMF k ν P t_end).toMeasure
        {x : Fin t_end → Bool |
          E (lastContext k a hka (fun i : Fin a ↦ x ⟨i.1, by omega⟩))
            (fun j : Fin L ↦ x ⟨a + j.1, by omega⟩) = true} ≤
      ENNReal.ofReal B_val := by
  classical
  rw [markovSeqPMF_toMeasure_apply']; refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  have hrew : ∀ x : Fin t_end → Bool,
      (if E (lastContext k a hka (fun i : Fin a ↦ x ⟨i.1, by omega⟩))
          (fun j : Fin L ↦ x ⟨a + j.1, by omega⟩) = true
        then markovSeqWeight k ν P t_end x else 0) =
      markovSeqWeight k ν P t_end x *
        (if E (lastContext k a hka (fun i : Fin a ↦ x ⟨i.1, by omega⟩))
            (fun j : Fin L ↦ x ⟨a + j.1, by omega⟩) = true
          then (1 : ℝ) else 0) := fun _ ↦ by split_ifs <;> ring
  simp_rw [hrew]
  have hcast : t_end = (a + L) + (t_end - (a + L)) := (Nat.add_sub_of_le hat).symm
  rw [sum_markovSeqWeight_cast hcast ν P,
    sum_markovSeqWeight_append (by omega : k ≤ a + L) ν P (t_end - (a + L))]
  have htail : ∀ (y' : Fin (a + L) → Bool) (z' : Fin (t_end - (a + L)) → Bool),
      E (lastContext k a hka (fun i : Fin a ↦ appendSeq y' z' (Fin.cast hcast ⟨i.1, by omega⟩)))
        (fun j : Fin L ↦ appendSeq y' z' (Fin.cast hcast ⟨a + j.1, by omega⟩)) =
      E (lastContext k a hka (prefixOf a L y')) (suffixOf a L y') := fun y' z' ↦ by
    have h1 : (fun i : Fin a ↦ appendSeq y' z' (Fin.cast hcast ⟨i.1, by omega⟩)) =
        prefixOf a L y' := by
      ext i; dsimp [prefixOf]; rw [appendSeq_apply, dite_eq_left (by have := i.2; dsimp; omega)]
    have h2 : (fun j : Fin L ↦ appendSeq y' z' (Fin.cast hcast ⟨a + j.1, by omega⟩)) =
        suffixOf a L y' := by
      ext j; dsimp [suffixOf]; rw [appendSeq_apply, dite_eq_left (by have := j.2; dsimp; omega)]
    rw [h1, h2]
  simp_rw [htail, ← Finset.sum_mul, sum_blockWeightSeq, one_mul,
    sum_markovSeqWeight_append hka ν P L, prefixOf_appendSeq, suffixOf_appendSeq]
  calc ∑ y : Fin a → Bool, markovSeqWeight k ν P a y *
          ∑ z : Fin L → Bool, blockWeightSeq P (lastContext k a hka y) L z *
            (if E (lastContext k a hka y) z = true then (1 : ℝ) else 0)
      ≤ ∑ y : Fin a → Bool, markovSeqWeight k ν P a y * B_val := Finset.sum_le_sum fun _ _ ↦
          mul_le_mul_of_nonneg_left (hbound _) (markovSeqWeight_nonneg _ _ _ _ _)
    _ = B_val := by rw [← Finset.sum_mul, sum_markovSeqWeight, one_mul]

end Papers.arxiv_2502_10178
