module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.BalancedGrouping

/-!
# Coin-Tape Probability Amplification and Boyer–Moore Majority Selection

This module formalizes independent coin-slice probability amplification (`3 / 4` to
`1 - 1 / (8 n)` via `6 * bitLen n + 17` repetitions), candidate sanitization, polynomial-list
equality testing, and Boyer–Moore majority selection for distinct-degree factorization lists in
`arXiv:2511.10851` (Section 2), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.coinSplitEquiv`,
  `Papers.arxiv_2511_10851.collectSlices`,
  `Papers.arxiv_2511_10851.majority_boost_prob`,
  `Papers.arxiv_2511_10851.bernoulli_one_sub_pow`: coin-vector splitting, sliced repetition,
  and Chernoff/union-bound amplification from `3 / 4` to `1 - 1 / (8 n)`.
* `Papers.arxiv_2511_10851.IsSanitizedCand`,
  `Papers.arxiv_2511_10851.isSanitizedCand_distinctDegreeFactors`,
  `Papers.arxiv_2511_10851.sanitizeCandProg`,
  `Papers.arxiv_2511_10851.sanitizeCandProg_spec`: structured degree-sum sanitization
  preserving valid DDF lists and capping intermediate comparison degrees.
* `Papers.arxiv_2511_10851.boyerMooreProg`,
  `Papers.arxiv_2511_10851.boyerMooreProg_isSanitized_and_bitCost_le`,
  `Papers.arxiv_2511_10851.boyerMooreProg_spec`: deterministic linear-time Boyer–Moore
  majority selector on candidate distinct-degree factorization lists.

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Theorem 2.1 leaf amplification (`\label{recur-split}`, lines 83, 92):
    `majority_boost_prob`, `sanitizeCandProg`, `boyerMooreProg`, `boyerMooreProg_spec`.

-/

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

/-! ### Coin-Tape Slicing and Chernoff Majority Amplification -/

/-- Equivalence splitting a `(a + b)`-bit coin vector into its prefix of length `a` and suffix
of length `b`. -/
@[expose] def coinSplitEquiv (a b : ℕ) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun c := (fun i ↦ c (Fin.castAdd b i), fun j ↦ c (Fin.natAdd a j))
  invFun p k := if h : (k : ℕ) < a then p.1 ⟨k, h⟩ else p.2 ⟨k - a, by omega⟩
  left_inv c := by
    funext k; dsimp only; split_ifs with h
    · exact congrArg c (Fin.ext rfl)
    · exact congrArg c (Fin.ext (by dsimp; omega))
  right_inv := by
    rintro ⟨f, g⟩; ext i
    · dsimp only; split_ifs with h
      · rfl
      · exact absurd i.isLt h
    · dsimp only; split_ifs with h
      · simp only [Fin.val_natAdd] at h; omega
      · exact congrArg g (Fin.ext (by simp [Fin.val_natAdd]))

@[simp]
theorem coinSplitEquiv_fst (a b : ℕ) (c : Fin (a + b) → Bool) (i : Fin a) :
    (coinSplitEquiv a b c).1 i = c (Fin.castAdd b i) := by rfl

@[simp]
theorem coinSplitEquiv_snd (a b : ℕ) (c : Fin (a + b) → Bool) (j : Fin b) :
    (coinSplitEquiv a b c).2 j = c (Fin.natAdd a j) := by rfl

private lemma ofFn_comp_cast {m n : ℕ} (h : m = n) (c : Fin n → Bool) :
    List.ofFn (c ∘ Fin.cast h) = List.ofFn c := by subst h; rfl

private lemma ofFn_take_castAdd {a b : ℕ} (c : Fin (a + b) → Bool) :
    (List.ofFn c).take a = List.ofFn (fun i : Fin a ↦ c (Fin.castAdd b i)) :=
  List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp

private lemma ofFn_drop_natAdd {a b : ℕ} (c : Fin (a + b) → Bool) :
    (List.ofFn c).drop a = List.ofFn (fun j : Fin b ↦ c (Fin.natAdd a j)) :=
  List.ext_getElem (by simp) fun j hj1 hj2 ↦ by
    simp only [List.getElem_drop, List.getElem_ofFn]; exact congrArg c (Fin.ext rfl)

/-- Evaluates `f` across `r` disjoint `m`-bit slices of a coin list, prepending results onto
`st.1`. -/
def collectSlices {β : Type*} (f : List Bool → β) (m : ℕ) :
    ℕ → List β × List Bool → List β × List Bool
  | 0, st => st
  | r + 1, st => collectSlices f m r (f (st.2.take m) :: st.1, st.2.drop m)

private lemma collectSlices_step_comm {β : Type*} (f : List Bool → β) (m : ℕ) :
    ∀ (r : ℕ) (st : List β × List Bool),
      (let p := collectSlices f m r st; (f (p.2.take m) :: p.1, p.2.drop m)) =
        collectSlices f m r (f (st.2.take m) :: st.1, st.2.drop m)
  | 0, _ => rfl
  | r + 1, _ => collectSlices_step_comm f m r _

/-- Relating `collectSlices` to `Computability.natIterVal`. -/
theorem collectSlices_eq_natIterVal {β : Type u} (f : List Bool → β) (m : ℕ) :
    ∀ (r : ℕ) (st : List β × List Bool),
      Computability.natIterVal r st (fun _ p ↦ (f (p.2.take m) :: p.1, p.2.drop m)) =
        collectSlices f m r st
  | 0, _ => rfl
  | r + 1, st => by
    rw [natIterVal_succ, collectSlices_eq_natIterVal f m r st]
    exact collectSlices_step_comm f m r st

private noncomputable def sliceWeight {β : Type*} (f : List Bool → β) (ans : β) (m : ℕ) :
    ∀ r : ℕ, (Fin (r * m) → Bool) → ℝ
  | 0, _ => 1
  | r + 1, c =>
    let p := coinSplitEquiv m (r * m) (c ∘ Fin.cast (by ring))
    (if Computability.propBool (f (List.ofFn p.1) = ans) then (1 : ℝ) else 2) *
      sliceWeight f ans m r p.2

private noncomputable def sliceBadCnt {β : Type*} (f : List Bool → β) (ans : β) (m : ℕ) :
    ∀ r : ℕ, (Fin (r * m) → Bool) → ℕ
  | 0, _ => 0
  | r + 1, c =>
    let p := coinSplitEquiv m (r * m) (c ∘ Fin.cast (by ring))
    (if Computability.propBool (f (List.ofFn p.1) = ans) then 0 else 1) +
      sliceBadCnt f ans m r p.2

/-- Majority amplification bound: `R = 6 * bitLen n + 17` independent repetitions of a
`(3 / 4)`-accurate procedure output a strict majority equal to `ans` with probability at least
`1 - 1 / (8 n)`. -/
theorem majority_boost_prob {β : Type*} (f : List Bool → β) (ans : β) (m n : ℕ)
    (hn : 1 ≤ n)
    (hGood : (3 / 4 : ℝ) * (2 : ℝ) ^ m ≤
      ((Finset.univ.filter fun c : Fin m → Bool ↦
        Computability.propBool (f (List.ofFn c) = ans) = true).card : ℝ)) :
    let R := 6 * Computability.bitLen n + 17
    (1 - 1 / (8 * (n : ℝ))) * (2 : ℝ) ^ (R * m) ≤
      ((Finset.univ.filter fun c : Fin (R * m) → Bool ↦
        R < 2 * ((collectSlices f m R ([], List.ofFn c)).1.filter
          (fun x ↦ Computability.propBool (x = ans))).length).card : ℝ) := by
  intro R
  let goodB : (Fin m → Bool) → Bool := fun c ↦ Computability.propBool (f (List.ofFn c) = ans)
  let w : (Fin m → Bool) → ℝ := fun c ↦ if goodB c then 1 else 2
  have hw_sum : ∑ c : Fin m → Bool, w c ≤ (5 / 4 : ℝ) * (2 : ℝ) ^ m := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → Bool))) (fun c ↦ goodB c = true)
    have hcast : ((Finset.univ.filter (fun c ↦ goodB c = true)).card : ℝ) +
        ((Finset.univ.filter (fun c ↦ ¬ goodB c = true)).card : ℝ) = (2 : ℝ) ^ m := by
      exact_mod_cast hpart.trans (by simp)
    have hsum : ∑ c : Fin m → Bool, w c =
        ((Finset.univ.filter (fun c ↦ goodB c = true)).card : ℝ) +
          2 * ((Finset.univ.filter (fun c ↦ ¬ goodB c = true)).card : ℝ) := by
      simp only [w, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    linarith
  have hw_nonneg : ∀ (r : ℕ) (y : Fin (r * m) → Bool), 0 ≤ sliceWeight f ans m r y := by
    intro r; induction r with
    | zero => intro _; simp [sliceWeight]
    | succ k ihk =>
      intro y; simp only [sliceWeight]; exact mul_nonneg (by split_ifs <;> norm_num) (ihk _)
  have hW_sum : ∀ r : ℕ, ∑ c : Fin (r * m) → Bool, sliceWeight f ans m r c ≤
      ((5 / 4 : ℝ) ^ r) * (2 : ℝ) ^ (r * m) := by
    intro r; induction r with
    | zero => simp [sliceWeight]
    | succ r ih =>
      have heq : m + r * m = (r + 1) * m := by ring
      let e : (Fin ((r + 1) * m) → Bool) ≃ (Fin m → Bool) × (Fin (r * m) → Bool) :=
        ((Equiv.arrowCongr (finCongr heq) (Equiv.refl Bool)).symm).trans (coinSplitEquiv m (r * m))
      have hre : ∑ c : Fin ((r + 1) * m) → Bool, sliceWeight f ans m (r + 1) c =
          ∑ p : (Fin m → Bool) × (Fin (r * m) → Bool), w p.1 * sliceWeight f ans m r p.2 :=
        Fintype.sum_equiv e _ _ fun c ↦ rfl
      rw [hre, Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      calc (∑ x : Fin m → Bool, w x) * (∑ y : Fin (r * m) → Bool, sliceWeight f ans m r y)
          ≤ ((5 / 4 : ℝ) * (2 : ℝ) ^ m) * (((5 / 4 : ℝ) ^ r) * (2 : ℝ) ^ (r * m)) :=
            mul_le_mul hw_sum ih (Finset.sum_nonneg fun y _ ↦ hw_nonneg r y) (by positivity)
        _ = ((5 / 4 : ℝ) ^ (r + 1)) * (2 : ℝ) ^ ((r + 1) * m) := by
            rw [pow_succ', ← heq, pow_add]; ring
  have hbad_rel : ∀ (r : ℕ) (acc : List β) (c : Fin (r * m) → Bool),
      ((collectSlices f m r (acc, List.ofFn c)).1.filter
        (fun x ↦ Computability.propBool (x = ans))).length + sliceBadCnt f ans m r c =
        (acc.filter (fun x ↦ Computability.propBool (x = ans))).length + r ∧
        (2 : ℝ) ^ (sliceBadCnt f ans m r c) ≤ sliceWeight f ans m r c := by
    intro r; induction r with
    | zero => intro acc c; simp [collectSlices, sliceBadCnt, sliceWeight]
    | succ r ih =>
      intro acc c; have heq : m + r * m = (r + 1) * m := by ring
      let c' : Fin (m + r * m) → Bool := c ∘ Fin.cast heq
      have hof : List.ofFn c = List.ofFn c' := (ofFn_comp_cast heq c).symm
      let p := coinSplitEquiv m (r * m) c'
      have htk : (List.ofFn c).take m = List.ofFn p.1 := by rw [hof]; exact ofFn_take_castAdd c'
      have hdr : (List.ofFn c).drop m = List.ofFn p.2 := by rw [hof]; exact ofFn_drop_natAdd c'
      obtain ⟨hcnt, hpw⟩ := ih (f (List.ofFn p.1) :: acc) p.2
      simp only [collectSlices, htk, hdr, sliceBadCnt, sliceWeight,
        show coinSplitEquiv m (r * m) (c ∘ Fin.cast heq) = p from rfl]
      cases hb : Computability.propBool (f (List.ofFn p.1) = ans)
      · simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte] at hcnt ⊢
        exact ⟨by omega, by rw [pow_add, pow_one]; linarith⟩
      · simp only [List.filter_cons, hb, ↓reduceIte, List.length_cons, zero_add, one_mul] at hcnt ⊢
        exact ⟨by omega, hpw⟩
  set t := 3 * (Computability.bitLen n + 3)
  have hRt : R = 2 * t - 1 := by dsimp [R, t]; omega
  let goodRun : (Fin (R * m) → Bool) → Prop := fun c ↦
    R < 2 * ((collectSlices f m R ([], List.ofFn c)).1.filter
      (fun x ↦ Computability.propBool (x = ans))).length
  let BadSet := (Finset.univ : Finset (Fin (R * m) → Bool)).filter fun c ↦ ¬ goodRun c
  have hBad_le : ∀ c ∈ BadSet, (2 : ℝ) ^ t ≤ sliceWeight f ans m R c := by
    intro c hc; simp only [BadSet, goodRun, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      at hc
    obtain ⟨hcnt, hpw⟩ := hbad_rel R [] c
    simp only [List.filter_nil, List.length_nil, zero_add] at hcnt
    exact le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : t ≤ _)) hpw
  have hmarkov : (2 : ℝ) ^ t * (BadSet.card : ℝ) ≤ ((5 / 4 : ℝ) ^ (2 * t)) * (2 : ℝ) ^ (R * m) := by
    calc (2 : ℝ) ^ t * (BadSet.card : ℝ) = ∑ _ ∈ BadSet, (2 : ℝ) ^ t := by simp [mul_comm]
      _ ≤ ∑ c ∈ BadSet, sliceWeight f ans m R c := Finset.sum_le_sum hBad_le
      _ ≤ ∑ c : Fin (R * m) → Bool, sliceWeight f ans m R c :=
          Finset.sum_le_univ_sum_of_nonneg fun c ↦ hw_nonneg R c
      _ ≤ ((5 / 4 : ℝ) ^ R) * (2 : ℝ) ^ (R * m) := hW_sum R
      _ ≤ ((5 / 4 : ℝ) ^ (2 * t)) * (2 : ℝ) ^ (R * m) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega : R ≤ 2 * t)) (by positivity)
  have hratio : ((25 / 32 : ℝ) ^ t) ≤ 1 / (8 * (n : ℝ)) := by
    have hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ Computability.bitLen n := by
      exact_mod_cast (bitLen_lt_two_pow n).le
    have h8n : 8 * (n : ℝ) ≤ (2 : ℝ) ^ (Computability.bitLen n + 3) := by
      rw [pow_add]; norm_num; linarith
    calc ((25 / 32 : ℝ) ^ t) ≤ (1 / 2 : ℝ) ^ (Computability.bitLen n + 3) := by
          dsimp [t]; rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by norm_num : ((25 / 32 : ℝ) ^ 3) ≤ 1 / 2) _
      _ = 1 / ((2 : ℝ) ^ (Computability.bitLen n + 3)) := one_div_pow 2 _
      _ ≤ 1 / (8 * (n : ℝ)) := one_div_le_one_div_of_le (by positivity) h8n
  have hBad_card : (BadSet.card : ℝ) ≤ (1 / (8 * (n : ℝ))) * (2 : ℝ) ^ (R * m) := by
    have hrew : ((5 / 4 : ℝ) ^ (2 * t)) = (2 : ℝ) ^ t * ((25 / 32 : ℝ) ^ t) := by
      rw [pow_mul, ← mul_pow]; norm_num
    rw [hrew, mul_assoc] at hmarkov
    exact (le_of_mul_le_mul_left hmarkov (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)).trans
      (mul_le_mul_of_nonneg_right hratio (by positivity))
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (R * m) → Bool))) goodRun
  have hcast : ((Finset.univ.filter goodRun).card : ℝ) + (BadSet.card : ℝ) =
      (2 : ℝ) ^ (R * m) := by exact_mod_cast hpart.trans (by simp)
  linarith

/-- Bernoulli inequality `1 - L * δ ≤ (1 - δ) ^ L` for `0 ≤ δ ≤ 1`. -/
theorem bernoulli_one_sub_pow {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∀ L : ℕ, 1 - (L : ℝ) * δ ≤ (1 - δ) ^ L
  | 0 => by simp
  | L + 1 => by
    have ih := bernoulli_one_sub_pow h0 h1 L
    have hprod : (1 - (L : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ (L + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (L : ℝ) * δ ^ 2 := by positivity
    have hexp : (1 - (L : ℝ) * δ) * (1 - δ) = 1 - ((L + 1 : ℕ) : ℝ) * δ + (L : ℝ) * δ ^ 2 := by
      push_cast; ring
    linarith

/-! ### Candidate Sanitization, Equality Check, and Boyer–Moore Majority Vote -/

/-- A candidate DDF list `L` is sanitized for degree `d` when `L.length = d` and the sum of its
entry degrees is at most `d`. -/
@[expose] def IsSanitizedCand {F : Type u} [Field F] (d : ℕ) (L : List F[X]) : Prop :=
  L.length = d ∧ (L.map Polynomial.natDegree).sum ≤ d

/-- Characterizing equivalence for `IsSanitizedCand`. -/
theorem isSanitizedCand_iff {F : Type u} [Field F] (d : ℕ) (L : List F[X]) :
    IsSanitizedCand d L ↔ L.length = d ∧ (L.map Polynomial.natDegree).sum ≤ d := by rfl

/-- `distinctDegreeFactors h` is always sanitized for `h.natDegree` when `h` is monic and
squarefree. -/
theorem isSanitizedCand_distinctDegreeFactors {F : Type u} [Field F] {h : F[X]}
    (hh_mon : h.Monic) (hh_sq : Squarefree h) :
    IsSanitizedCand h.natDegree (distinctDegreeFactors h) := by
  obtain ⟨hlen, hmon_irred, hprod⟩ := isDistinctDegreeFactorization_iff.mp
    (isDistinctDegreeFactorization_distinctDegreeFactors hh_mon hh_sq)
  refine ⟨hlen, ?_⟩
  have hdeg := (natDegree_list_prod_of_monic (L := distinctDegreeFactors h) fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact (hmon_irred i hi).1).2
  rw [hprod] at hdeg; omega

private lemma isSanitizedCand_replicate_one {F : Type u} [Field F] (d : ℕ) :
    IsSanitizedCand d (List.replicate d (1 : F[X])) := by simp [IsSanitizedCand]

private def sanStep {F : Type u} [Field F] (d s : ℕ) (p : F[X]) : ℕ :=
  if s ≤ d then (if d < p.natDegree then d + 1 else s + p.natDegree) else s

private lemma foldl_sanStep_le_iff {F : Type u} [Field F] (d : ℕ) :
    ∀ (xs : List F[X]) (s : ℕ),
      xs.foldl (sanStep d) s ≤ d ↔ s + (xs.map Polynomial.natDegree).sum ≤ d
  | [], s => by simp
  | p :: tl, s => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, sanStep]
    by_cases hs : s ≤ d
    · by_cases hp : d < p.natDegree <;>
        simp only [hs, hp, ↓reduceIte, foldl_sanStep_le_iff d tl] <;> omega
    · simp only [hs, ↓reduceIte, foldl_sanStep_le_iff d tl]; omega

private def sanStepExpr {V : Computability.ValTy → Type u} (d d1 s : V .nat) (p : V .poly) :
    Computability.AlgExpr V .nat :=
  .letBind (.natLe s d) fun stillOk ↦
  .ite stillOk
    (.letBind (.polyDeg p) fun dp ↦ .letBind (.natLt d dp) fun big ↦
     .ite big (.var d1) (.natAdd s dp))
    (.var s)

/-- Deterministic program sanitizing a candidate DDF list `(cand, d)` to length `d` and degree
sum at most `d`, returning `List.replicate d 1` on malformed inputs. -/
def sanitizeCandProg :
    Computability.AlgProg.{u} (.prod (.list .poly) .nat) (.list .poly) where
  expr inp :=
    .letBind (.fst inp) fun cand ↦ .letBind (.snd inp) fun d ↦
    .letBind (.natLit 1) fun oneN ↦ .letBind (.natAdd d oneN) fun d1 ↦
    .letBind (.listTake d1 cand) fun pre ↦ .letBind (.listLength pre) fun len ↦
    .letBind (.natEq len d) fun lenOk ↦ .letBind .polyOne fun oneP ↦
    .ite lenOk
      (.letBind (.natLit 0) fun z ↦
       .letBind (.listFoldl pre z (sanStepExpr d d1)) fun degSum ↦
       .letBind (.natLe degSum d) fun sumOk ↦
       .ite sumOk (.var pre) (.listReplicate d oneP))
      (.listReplicate d oneP)

private def sanPot (d M s : ℕ) : ℕ := s + if d < s then M else 0

/-- Specification and bit-cost bound for `sanitizeCandProg`. -/
theorem sanitizeCandProg_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (cand : List F[X]) {d M : ℕ} (hd : 1 ≤ d) (hM : ∀ p ∈ cand, p.natDegree ≤ M) :
    IsSanitizedCand d (sanitizeCandProg.eval F (cand, d)) ∧
      (IsSanitizedCand d cand → sanitizeCandProg.eval F (cand, d) = cand) ∧
      sanitizeCandProg.bitCost F mc (cand, d) ≤
        26 * (d + M) * (Computability.bitLen d + Computability.bitLen (Fintype.card F)) := by
  set qBits := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  let stepF := sanStepExpr (V := Computability.ValTy.Sem F) (ULift.up d) (ULift.up (d + 1))
  have hstep_ev : ∀ (s : ℕ) (p : F[X]),
      Computability.evalExpr F (stepF (ULift.up s) p) = ULift.up (sanStep d s p) := fun s p ↦ by
    dsimp only [stepF, sanStepExpr]
    simp only [evalExpr_letBind, evalExpr_natLe, evalExpr_ite, evalExpr_polyDeg, evalExpr_natLt,
      evalExpr_var, evalExpr_natAdd]
    by_cases hs : s ≤ d <;> by_cases hp : d < p.natDegree <;> simp [sanStep, hs, hp]
  have hfold : ∀ (xs : List F[X]) (s : ℕ), (∀ p ∈ xs, p.natDegree ≤ M) → s ≤ 2 * d →
      Computability.evalExpr F (.listFoldl (a := .poly) xs (ULift.up s) stepF) =
        ULift.up (xs.foldl (sanStep d) s) ∧
      xs.foldl (sanStep d) s ≤ 2 * d ∧
      Computability.bitCostExpr F mc (.listFoldl (a := .poly) xs (ULift.up s) stepF) ≤
        1 + xs.length * (7 * (Computability.bitLen d + qBits)) +
          2 * (sanPot d M (xs.foldl (sanStep d) s) - sanPot d M s) * qBits := by
    intro xs; induction xs with
    | nil =>
      intro s _ hs
      exact ⟨rfl, hs, by rw [bitCostExpr_listFoldl, listFoldlCost_nil]; simp⟩
    | cons p tl ih =>
      intro s hxs hs
      have hpM : p.natDegree ≤ M := hxs p List.mem_cons_self
      set s' := sanStep d s p
      have hs' : s' ≤ 2 * d := by dsimp [s', sanStep]; split_ifs <;> omega
      have hpot_step : sanPot d M s ≤ sanPot d M s' := by
        dsimp [sanPot, s', sanStep]; split_ifs <;> omega
      obtain ⟨ih_ev, ih_le, ih_cost⟩ := ih s' (fun q hq ↦ hxs q (List.mem_cons_of_mem p hq)) hs'
      have hsc : Computability.bitCostExpr F mc (stepF (ULift.up s) p) ≤
          6 * (Computability.bitLen d + qBits) + 2 * (sanPot d M s' - sanPot d M s) * qBits := by
        dsimp only [stepF, sanStepExpr]
        simp only [bitCostExpr_letBind, bitCostExpr_natLe, bitCostExpr_ite, bitCostExpr_polyDeg,
          bitCostExpr_natLt, bitCostExpr_var, bitCostExpr_natAdd, evalExpr_natLe, evalExpr_polyDeg,
          evalExpr_natLt, hcard_q]
        have hbs := (Computability.bitLen_mono hs).trans (bitLen_two_mul_le d)
        by_cases hsd : s ≤ d
        · by_cases hdp : d < p.natDegree
          · have hpd : p.natDegree + 1 ≤ sanPot d M s' - sanPot d M s := by
              dsimp [sanPot, s', sanStep]
              simp only [hsd, hdp, ↓reduceIte, Nat.lt_succ_self, Nat.not_lt.mpr hsd]; omega
            have hbp : Computability.bitLen p.natDegree ≤
                (sanPot d M s' - sanPot d M s) * qBits :=
              ((bitLen_le_self (by omega)).trans (by omega : p.natDegree ≤ _)).trans
                (Nat.le_mul_of_pos_right _ hq_pos)
            have hdeg : Computability.degSize p * qBits ≤
                (sanPot d M s' - sanPot d M s) * qBits :=
              Nat.mul_le_mul_right qBits (by rw [Computability.degSize_def]; exact hpd)
            simp only [hsd, hdp, decide_true, ↓reduceIte]
            rw [show 2 * (sanPot d M s' - sanPot d M s) * qBits =
              2 * ((sanPot d M s' - sanPot d M s) * qBits) by ring]; omega
          · have hbp : Computability.bitLen p.natDegree ≤ Computability.bitLen d :=
              Computability.bitLen_mono (by omega)
            have hpd : p.natDegree ≤ sanPot d M s' - sanPot d M s := by
              dsimp [sanPot, s', sanStep]
              simp only [hsd, hdp, ↓reduceIte, Nat.not_lt.mpr hsd]; split_ifs <;> omega
            have hdeg : Computability.degSize p * qBits ≤
                qBits + (sanPot d M s' - sanPot d M s) * qBits := by
              rw [Computability.degSize_def, Nat.add_mul, one_mul, Nat.add_comm]
              exact Nat.add_le_add_left (Nat.mul_le_mul_right qBits hpd) qBits
            simp only [hsd, hdp, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [show 2 * (sanPot d M s' - sanPot d M s) * qBits =
              2 * ((sanPot d M s' - sanPot d M s) * qBits) by ring]; omega
        · simp only [hsd, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      rw [evalExpr_listFoldl, List.foldl_cons, hstep_ev, ← evalExpr_listFoldl]
      refine ⟨ih_ev, ih_le, ?_⟩
      rw [bitCostExpr_listFoldl, listFoldlCost_cons, hstep_ev]
      rw [bitCostExpr_listFoldl] at ih_cost
      have hpot_tl : ∀ (ys : List F[X]) (u : ℕ),
          sanPot d M u ≤ sanPot d M (ys.foldl (sanStep d) u) := by
        intro ys; induction ys with
        | nil => intro _; exact le_rfl
        | cons q qt iq =>
          intro u
          have h1 : sanPot d M u ≤ sanPot d M (sanStep d u q) := by
            dsimp [sanPot, sanStep]; split_ifs <;> omega
          exact h1.trans (iq _)
      have hpot_tail := hpot_tl tl s'
      have htel : (sanPot d M s' - sanPot d M s) +
          (sanPot d M (tl.foldl (sanStep d) s') - sanPot d M s') =
          sanPot d M (tl.foldl (sanStep d) s') - sanPot d M s := by omega
      have hmul : 2 * (sanPot d M (tl.foldl (sanStep d) s') - sanPot d M s) * qBits =
          2 * (sanPot d M s' - sanPot d M s) * qBits +
            2 * (sanPot d M (tl.foldl (sanStep d) s') - sanPot d M s') * qBits := by
        rw [← htel]; ring
      have hlen_m : (tl.length + 1) * (7 * (Computability.bitLen d + qBits)) =
          tl.length * (7 * (Computability.bitLen d + qBits)) +
            7 * (Computability.bitLen d + qBits) := by ring
      simp only [List.length_cons, List.foldl_cons, show sanStep d s p = s' from rfl]
      rw [hmul, hlen_m]; omega
  set pre := cand.take (d + 1)
  have hpre_len_iff : pre.length = d ↔ cand.length = d := by simp [pre]; omega
  obtain ⟨hf_ev, hf_le, hf_cost⟩ :=
    hfold pre 0 (fun p hp ↦ hM p (List.mem_of_mem_take hp)) (by omega)
  have heval_eq : sanitizeCandProg.eval F (cand, d) =
      if cand.length = d ∧ (cand.map Polynomial.natDegree).sum ≤ d then cand
      else List.replicate d 1 := by
    rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      (toSem_list_poly cand).1, Computability.AlgType.toSem_nat, (toSem_list_poly _).2]
    dsimp only [sanitizeCandProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_natLit, evalExpr_natAdd,
      evalExpr_listTake, evalExpr_listLength, evalExpr_natEq, evalExpr_polyOne, evalExpr_ite,
      evalExpr_natLe, evalExpr_var, evalExpr_listReplicate,
      show (Equiv.ulift.symm d : ULift.{u} ℕ).down = d from rfl]
    change (if decide (pre.length = d) = true then
        if decide ((Computability.evalExpr F
          (.listFoldl (a := .poly) pre (ULift.up 0) stepF)).down ≤ d) = true
        then pre else List.replicate d 1
      else List.replicate d 1) = _
    rw [hf_ev]
    by_cases hlen : cand.length = d
    · have hpl : pre.length = d := hpre_len_iff.mpr hlen
      have hiff := foldl_sanStep_le_iff d cand 0; rw [zero_add] at hiff
      have hpre_eq : pre = cand := List.take_of_length_le (by omega)
      rw [hpl, hpre_eq]
      by_cases hsum : (cand.map Polynomial.natDegree).sum ≤ d
      · simp [hlen, hsum, hiff.mpr hsum]
      · simp [hlen, hsum, show ¬ cand.foldl (sanStep d) 0 ≤ d from fun h ↦ hsum (hiff.mp h)]
    · simp [hlen, show ¬ pre.length = d from fun h ↦ hlen (hpre_len_iff.mp h)]
  refine ⟨by
    rw [heval_eq]
    split_ifs with hc
    · exact hc
    · exact isSanitizedCand_replicate_one d,
    fun ⟨hl, hs⟩ ↦ by simp [heval_eq, hl, hs], ?_⟩
  rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    (toSem_list_poly cand).1, Computability.AlgType.toSem_nat]
  dsimp only [sanitizeCandProg]
  simp only [evalExpr_fst, evalExpr_snd, evalExpr_natLit, evalExpr_natAdd, evalExpr_listTake,
    evalExpr_listLength, evalExpr_natEq, evalExpr_polyOne, evalExpr_natLe, bitCostExpr_letBind,
    bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_natLit, bitCostExpr_natAdd, bitCostExpr_listTake,
    bitCostExpr_listLength, bitCostExpr_natEq, bitCostExpr_polyOne, bitCostExpr_ite,
    bitCostExpr_natLe, bitCostExpr_var, bitCostExpr_listReplicate, hcard_q,
    Computability.bitLen_zero, Computability.bitLen_one,
    show (Equiv.ulift.symm d : ULift.{u} ℕ).down = d from rfl]
  change 1 + (1 + (1 + (max (Computability.bitLen d) 1 + (min (d + 1) cand.length + 1 +
    (1 + (max (Computability.bitLen pre.length) (Computability.bitLen d) + (qBits +
      (1 + if decide (pre.length = d) = true then
        1 + (Computability.bitCostExpr F mc (.listFoldl (a := .poly) pre (ULift.up 0) stepF) +
          (max (Computability.bitLen (Computability.evalExpr F
            (.listFoldl (a := .poly) pre (ULift.up 0) stepF)).down) (Computability.bitLen d) +
            (1 + if decide ((Computability.evalExpr F
              (.listFoldl (a := .poly) pre (ULift.up 0) stepF)).down ≤ d) = true
              then 0 else d + 1)))
      else d + 1)))))))) ≤ 26 * (d + M) * (Computability.bitLen d + qBits)
  rw [hf_ev]
  have hb_pre := (Computability.bitLen_mono
    ((List.length_take_le (d + 1) cand).trans (by omega : d + 1 ≤ 2 * d))).trans
      (bitLen_two_mul_le d)
  have hb_fin := (Computability.bitLen_mono hf_le).trans (bitLen_two_mul_le d)
  have hmin_le : min (d + 1) cand.length ≤ d + 1 := min_le_left _ _
  have hpot_fin : sanPot d M (pre.foldl (sanStep d) 0) - sanPot d M 0 ≤ 2 * d + M := by
    dsimp [sanPot]; split_ifs <;> omega
  set U := Computability.bitLen d + qBits
  have hbd_pos : 1 ≤ Computability.bitLen d := Computability.bitLen_pos d
  have hU_ge2 : 2 ≤ U := by omega
  have hd_dU : 2 * d ≤ d * U := Nat.mul_comm 2 d ▸ Nat.mul_le_mul_left d hU_ge2
  have hU_dU : U ≤ d * U := Nat.le_mul_of_pos_left U hd
  have hpot_ub : 2 * (sanPot d M (pre.foldl (sanStep d) 0) - sanPot d M 0) * qBits ≤
      4 * (d * U) + 2 * (M * U) := by
    calc 2 * (sanPot d M (pre.foldl (sanStep d) 0) - sanPot d M 0) * qBits
        ≤ 2 * (2 * d + M) * U :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpot_fin) (by omega : qBits ≤ U)
      _ = 4 * (d * U) + 2 * (M * U) := by ring
  have hbd_le : Computability.bitLen d ≤ U := by omega
  have hq_le : qBits ≤ U := by omega
  have hb_pre_le : Computability.bitLen pre.length ≤ 2 * U :=
    hb_pre.trans (Nat.mul_le_mul_left 2 hbd_le)
  have hb_fin_le : Computability.bitLen (pre.foldl (sanStep d) 0) ≤ 2 * U :=
    hb_fin.trans (Nat.mul_le_mul_left 2 hbd_le)
  rw [show 26 * (d + M) * U = 26 * (d * U) + 26 * (M * U) by ring]
  by_cases hpl : pre.length = d
  · have hpl7 : pre.length * (7 * U) = 7 * (d * U) := by rw [hpl]; ring
    rw [hpl7] at hf_cost
    simp only [hpl, decide_true, ↓reduceIte]
    split_ifs <;> omega
  · simp only [hpl, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private def eqStepExpr {V : Computability.ValTy → Type u} (ys : V (.list .poly))
    (st : V (.prod .bool .nat)) (x : V .poly) : Computability.AlgExpr V (.prod .bool .nat) :=
  .letBind (.fst st) fun ok ↦ .letBind (.snd st) fun j ↦ .letBind (.natLit 1) fun oneN ↦
  .letBind (.natAdd j oneN) fun j1 ↦
  .ite ok
    (.letBind .polyOne fun oneP ↦ .letBind (.listGetD ys j oneP) fun y ↦
     .letBind (.polyEq x y) fun eq ↦ .pair eq j1)
    (.pair ok j1)

private def polyListEqProg :
    Computability.AlgProg.{u} (.prod (.list .poly) (.list .poly)) .bool where
  expr inp :=
    .letBind (.fst inp) fun xs ↦ .letBind (.snd inp) fun ys ↦
    .letBind (.listLength xs) fun lx ↦ .letBind (.listLength ys) fun ly ↦
    .letBind (.natEq lx ly) fun sameLen ↦
    .ite sameLen
      (.letBind (.boolLit true) fun tr ↦ .letBind (.natLit 0) fun z ↦
       .letBind (.pair tr z) fun st0 ↦
       .letBind (.listFoldl xs st0 (eqStepExpr ys)) fun stf ↦ .fst stf)
      (.boolLit false)

private lemma polyListEqProg_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {d : ℕ} (hd : 1 ≤ d) {xs ys : List F[X]} (hxs : IsSanitizedCand d xs)
    (hys : IsSanitizedCand d ys) :
    polyListEqProg.eval F (xs, ys) = Computability.propBool (xs = ys) ∧
      polyListEqProg.bitCost F mc (xs, ys) ≤
        26 * d * (Computability.bitLen d + Computability.bitLen (Fintype.card F)) := by
  set qBits := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  have hfold : ∀ (us : List F[X]) (ok : Bool) (j : ℕ), j + us.length = d →
      (us.map Polynomial.natDegree).sum ≤ d →
      Computability.evalExpr F (.listFoldl (a := .poly) us (ULift.up ok, ULift.up j)
        (eqStepExpr ys)) =
        (ULift.up (ok && Computability.propBool (us = (ys.drop j).take us.length)), ULift.up d) ∧
      Computability.bitCostExpr F mc (.listFoldl (a := .poly) us (ULift.up ok, ULift.up j)
        (eqStepExpr ys)) ≤
        1 + us.length * (7 * (Computability.bitLen d + qBits)) +
          2 * ((us.map Polynomial.natDegree).sum +
            ((ys.drop j).map Polynomial.natDegree).sum) * qBits := by
    intro us; induction us with
    | nil =>
      intro ok j hj _
      refine ⟨by simp [hj.symm], by rw [bitCostExpr_listFoldl, listFoldlCost_nil]; simp⟩
    | cons x tl ih =>
      intro ok j hj hsum
      have hj_lt : j < ys.length := by rw [hys.1]; simp only [List.length_cons] at hj; omega
      have hy_get : ys.getD j 1 = ys[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
      have hdrop : ys.drop j = ys[j] :: ys.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
      have htk : (ys.drop j).take (tl.length + 1) =
          ys[j] :: (ys.drop (j + 1)).take tl.length := by
        rw [hdrop, List.take_succ_cons]
      have hst_ev : Computability.evalExpr F
          (eqStepExpr ys (ULift.up ok, ULift.up j) x) =
          (ULift.up (ok && Computability.propBool (x = ys[j])), ULift.up (j + 1)) := by
        dsimp only [eqStepExpr]
        simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_natLit, evalExpr_natAdd,
          evalExpr_ite, evalExpr_polyOne, evalExpr_listGetD, evalExpr_polyEq, evalExpr_pair]
        rw [hy_get]; cases ok <;> rfl
      have hsum_tl : (tl.map Polynomial.natDegree).sum ≤ d := by
        simp only [List.map_cons, List.sum_cons] at hsum; omega
      obtain ⟨ih_ev, ih_c⟩ := ih (ok && Computability.propBool (x = ys[j])) (j + 1)
        (by simp only [List.length_cons] at hj; omega) hsum_tl
      rw [evalExpr_listFoldl, List.foldl_cons, hst_ev, ← evalExpr_listFoldl]
      refine ⟨?_, ?_⟩
      · rw [ih_ev, Bool.and_assoc, List.length_cons, htk]
        congr 2; congr 1
        refine Bool.eq_iff_iff.mpr ?_
        simp only [Bool.and_eq_true, Computability.propBool_eq_true_iff, List.cons.injEq]
      · rw [bitCostExpr_listFoldl, listFoldlCost_cons, hst_ev]
        rw [bitCostExpr_listFoldl] at ih_c
        have hx_le : x.natDegree ≤ d := by simp only [List.map_cons, List.sum_cons] at hsum; omega
        have hy_le : ys[j].natDegree ≤ d :=
          (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj_lt))).trans hys.2
        have hbj : Computability.bitLen j ≤ Computability.bitLen d :=
          Computability.bitLen_mono (by simp only [List.length_cons] at hj; omega)
        have hdeg_le : max (Computability.degSize x) (Computability.degSize ys[j]) * qBits ≤
            qBits + (x.natDegree + ys[j].natDegree) * qBits := by
          simp only [Computability.degSize_def]
          rw [show max (x.natDegree + 1) (ys[j].natDegree + 1) =
            max x.natDegree ys[j].natDegree + 1 by omega, Nat.add_mul, one_mul, Nat.add_comm]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right qBits (max_le (by omega) (by omega))) _
        have hsc : Computability.bitCostExpr F mc (eqStepExpr ys (ULift.up ok, ULift.up j) x) ≤
            6 * (Computability.bitLen d + qBits) + 2 * (x.natDegree + ys[j].natDegree) * qBits := by
          dsimp only [eqStepExpr]
          simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_natLit,
            bitCostExpr_natAdd, bitCostExpr_ite, bitCostExpr_polyOne, bitCostExpr_listGetD,
            bitCostExpr_polyEq, bitCostExpr_pair, evalExpr_fst, evalExpr_snd, evalExpr_natLit,
            evalExpr_natAdd, evalExpr_polyOne, evalExpr_listGetD, evalExpr_polyEq, hcard_q,
            Computability.bitLen_one]
          rw [hy_get]
          have hmul_2 : (x.natDegree + ys[j].natDegree) * qBits ≤
              2 * (x.natDegree + ys[j].natDegree) * qBits := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
          have hb_pos : 1 ≤ Computability.bitLen d := Computability.bitLen_pos _
          cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        rw [hdrop, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
        have hlen_m : (tl.length + 1) * (7 * (Computability.bitLen d + qBits)) =
            tl.length * (7 * (Computability.bitLen d + qBits)) +
              7 * (Computability.bitLen d + qBits) := by ring
        have hdeg_m : 2 * (x.natDegree + (tl.map Polynomial.natDegree).sum +
            (ys[j].natDegree + ((ys.drop (j + 1)).map Polynomial.natDegree).sum)) * qBits =
            2 * (x.natDegree + ys[j].natDegree) * qBits +
              2 * ((tl.map Polynomial.natDegree).sum +
                ((ys.drop (j + 1)).map Polynomial.natDegree).sum) * qBits := by ring
        rw [hlen_m, hdeg_m]; omega
  obtain ⟨hf_ev, hf_c⟩ := hfold xs true 0 (by simpa using hxs.1) hxs.2
  have htk_ys : (ys.drop 0).take xs.length = ys := by
    simp [List.take_of_length_le (hys.1.trans hxs.1.symm).le]
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      (toSem_list_poly xs).1, (toSem_list_poly ys).1, Computability.AlgType.toSem_bool]
    dsimp only [polyListEqProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_listLength, evalExpr_natEq,
      evalExpr_ite, evalExpr_boolLit, evalExpr_natLit, evalExpr_pair, hxs.1, hys.1, decide_true,
      ↓reduceIte]
    change (Computability.evalExpr F (.listFoldl (a := .poly) xs (ULift.up true, ULift.up 0)
      (eqStepExpr ys))).1.down = _
    rw [hf_ev, htk_ys]; simp
  · rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      (toSem_list_poly xs).1, (toSem_list_poly ys).1]
    dsimp only [polyListEqProg]
    simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_listLength,
      bitCostExpr_natEq, bitCostExpr_ite, bitCostExpr_boolLit, bitCostExpr_natLit, bitCostExpr_pair,
      evalExpr_fst, evalExpr_snd, evalExpr_listLength, evalExpr_natEq, evalExpr_boolLit,
      evalExpr_natLit, evalExpr_pair, hxs.1, hys.1, decide_true, ↓reduceIte,
      Computability.bitLen_zero]
    rw [hxs.1, List.drop_zero] at hf_c
    set U := Computability.bitLen d + qBits
    have hd_pos : 1 ≤ d * U := Nat.mul_pos hd (by omega)
    have hxs_sum : (xs.map Polynomial.natDegree).sum ≤ d := hxs.2
    have hys_sum : (ys.map Polynomial.natDegree).sum ≤ d := hys.2
    have hdeg_ub : 2 * ((xs.map Polynomial.natDegree).sum +
        (ys.map Polynomial.natDegree).sum) * qBits ≤ 4 * (d * U) := by
      calc 2 * ((xs.map Polynomial.natDegree).sum + (ys.map Polynomial.natDegree).sum) * qBits
          ≤ 2 * (d + d) * U := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
        _ = 4 * (d * U) := by ring
    rw [show 26 * d * U = 26 * (d * U) by ring]
    have h7 : d * (7 * U) = 7 * (d * U) := by ring
    rw [h7] at hf_c
    have hfin_c : 1 + (1 + (1 + (1 + (max (Computability.bitLen d) (Computability.bitLen d) +
        (1 + (1 + (1 + (1 + (Computability.bitCostExpr F mc (.listFoldl (a := .poly) xs
          (ULift.up true, ULift.up 0) (eqStepExpr ys)) + 1))))))))) ≤ 26 * (d * U) := by
      rw [max_self]
      have : Computability.bitLen d ≤ d * U := (by omega : Computability.bitLen d ≤ U).trans
        (Nat.le_mul_of_pos_left U hd)
      omega
    exact hfin_c

private def bmStep {α : Type*} (eq : α → α → Bool) (st : α × ℕ) (x : α) : α × ℕ :=
  if st.2 = 0 then (x, 1) else if eq st.1 x then (st.1, st.2 + 1) else (st.1, st.2 - 1)

private def bmStepExpr {V : Computability.ValTy → Type u} (z : V .nat)
    (st : V (.prod (.list .poly) .nat)) (x : V (.list .poly)) :
    Computability.AlgExpr V (.prod (.list .poly) .nat) :=
  .letBind (.fst st) fun cand ↦ .letBind (.snd st) fun cnt ↦
  .letBind (.natLit 1) fun oneN ↦ .letBind (.natEq cnt z) fun isZ ↦
  .ite isZ (.pair x oneN)
    (.letBind (.pair cand x) fun cx ↦ .letBind (polyListEqProg.expr cx) fun same ↦
     .ite same (.letBind (.natAdd cnt oneN) fun c1 ↦ .pair cand c1)
       (.letBind (.natSub cnt oneN) fun c1 ↦ .pair cand c1))

/-- Structured Boyer–Moore majority selection program on candidate DDF lists `(cands, (d, n))`.
Every candidate is sanitized to degree sum `≤ d` before pairwise comparison. -/
def boyerMooreProg :
    Computability.AlgProg.{u} (.prod (.list (.list .poly)) (.prod .nat .nat)) (.list .poly) where
  expr inp :=
    .letBind (.fst inp) fun cands ↦ .letBind (.snd inp) fun dn ↦
    .letBind (.fst dn) fun d ↦ .letBind .nil fun emp ↦
    .letBind (.listFoldl cands emp fun acc c ↦
      .letBind (.pair c d) fun cd ↦ .letBind (sanitizeCandProg.expr cd) fun cs ↦
      .cons cs acc) fun sanRev ↦
    .letBind (.listReverse sanRev) fun san ↦
    .letBind (.polyOne) fun oneP ↦ .letBind (.listReplicate d oneP) fun defCand ↦
    .letBind (.natLit 0) fun z ↦ .letBind (.pair defCand z) fun st0 ↦
    .letBind (.listFoldl san st0 (bmStepExpr z)) fun stf ↦
    .fst stf

private lemma boyerMooreProg_core {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (cands : List (List F[X])) {d M : ℕ} (hd : 1 ≤ d)
    (hM : ∀ L ∈ cands, ∀ p ∈ L, p.natDegree ≤ M) :
    let sanList := cands.map fun c ↦ sanitizeCandProg.eval F (c, d)
    let eqP := fun a b : List F[X] ↦ Computability.propBool (a = b)
    (∀ c ∈ sanList, IsSanitizedCand d c) ∧
      boyerMooreProg.eval F (cands, (d, 0)) =
        (sanList.foldl (bmStep eqP) (List.replicate d 1, 0)).1 ∧
      IsSanitizedCand d (boyerMooreProg.eval F (cands, (d, 0))) ∧
      boyerMooreProg.bitCost F mc (cands, (d, 0)) ≤
        85 * (cands.length + 1) * (d + M) *
          (Computability.bitLen (d + cands.length + 1) +
            Computability.bitLen (Fintype.card F)) := by
  classical
  set qBits := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  set bD := Computability.bitLen (d + cands.length + 1)
  have hbD_pos : 1 ≤ bD := Computability.bitLen_pos _
  let sanList := cands.map fun c ↦ sanitizeCandProg.eval F (c, d)
  have hsan_ok : ∀ c ∈ sanList, IsSanitizedCand d c := by
    intro c hc; obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact (sanitizeCandProg_spec mc c0 hd (hM c0 hc0)).1
  let eqP := fun a b : List F[X] ↦ Computability.propBool (a = b)
  let sanStepE : Computability.ValTy.Sem F (.list (.list .poly)) →
      Computability.ValTy.Sem F (.list .poly) →
      Computability.AlgExpr (Computability.ValTy.Sem F) (.list (.list .poly)) := fun acc c ↦
    .letBind (.pair c (ULift.up d)) fun cd ↦
    .letBind (sanitizeCandProg.expr cd) fun cs ↦ .cons cs acc
  have hsan_fold : ∀ (xs acc : List (List F[X])),
      (∀ L ∈ xs, ∀ p ∈ L, p.natDegree ≤ M) →
      Computability.evalExpr F (.listFoldl (a := .list .poly) xs acc sanStepE) =
        (xs.map fun c ↦ sanitizeCandProg.eval F (c, d)).reverse ++ acc ∧
      Computability.bitCostExpr F mc (.listFoldl (a := .list .poly) xs acc sanStepE) ≤
        1 + xs.length * (3 + 26 * (d + M) * (Computability.bitLen d + qBits)) := by
    intro xs; induction xs with
    | nil => intro acc _; exact ⟨by simp, by rw [bitCostExpr_listFoldl, listFoldlCost_nil]; simp⟩
    | cons c tl ih =>
      intro acc hxs
      have hsc_ev := evalExpr_prog sanitizeCandProg (R := F) (β := List F[X]) (c, d)
      have hsc_c := bitCostExpr_prog mc sanitizeCandProg (R := F) (c, d)
      rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
        (toSem_list_poly c).1, Computability.AlgType.toSem_nat, (toSem_list_poly _).1]
        at hsc_ev
      rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
        (toSem_list_poly c).1, Computability.AlgType.toSem_nat] at hsc_c
      have hsc_ev' : Computability.evalExpr F (sanitizeCandProg.expr (c, ULift.up d)) =
          sanitizeCandProg.eval F (c, d) := hsc_ev
      have hsc_c' : Computability.bitCostExpr F mc (sanitizeCandProg.expr (c, ULift.up d)) =
          sanitizeCandProg.bitCost F mc (c, d) := hsc_c
      have hse_ev : Computability.evalExpr F (sanStepE acc c) =
          sanitizeCandProg.eval F (c, d) :: acc := by
        dsimp only [sanStepE]; rw [evalExpr_letBind, evalExpr_pair, evalExpr_letBind, hsc_ev']
        rfl
      have hse_c : Computability.bitCostExpr F mc (sanStepE acc c) ≤
          2 + 26 * (d + M) * (Computability.bitLen d + qBits) := by
        dsimp only [sanStepE]
        rw [bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind, hsc_c',
          bitCostExpr_cons]
        have hspec_c : sanitizeCandProg.bitCost F mc (c, d) ≤
            26 * (d + M) * (Computability.bitLen d + qBits) :=
          (sanitizeCandProg_spec mc c hd (hxs c List.mem_cons_self)).2.2
        omega
      obtain ⟨ih_ev, ih_c⟩ := ih (sanitizeCandProg.eval F (c, d) :: acc)
        fun L hL ↦ hxs L (List.mem_cons_of_mem _ hL)
      rw [evalExpr_listFoldl, List.foldl_cons, hse_ev, ← evalExpr_listFoldl]
      refine ⟨by rw [ih_ev]; simp [List.append_assoc], ?_⟩
      rw [bitCostExpr_listFoldl, listFoldlCost_cons, hse_ev]; rw [bitCostExpr_listFoldl] at ih_c
      simp only [List.length_cons]
      have hmul : (tl.length + 1) * (3 + 26 * (d + M) * (Computability.bitLen d + qBits)) =
          tl.length * (3 + 26 * (d + M) * (Computability.bitLen d + qBits)) +
            (3 + 26 * (d + M) * (Computability.bitLen d + qBits)) := by ring
      rw [hmul]; omega
  let bmStepE := bmStepExpr (V := Computability.ValTy.Sem F) (ULift.up 0)
  have hbm_fold : ∀ (xs : List (List F[X])) (cand : List F[X]) (cnt : ℕ),
      IsSanitizedCand d cand → (∀ y ∈ xs, IsSanitizedCand d y) → cnt + xs.length ≤ cands.length →
      Computability.evalExpr F (.listFoldl (a := .list .poly) xs (cand, ULift.up cnt) bmStepE) =
        ((xs.foldl (bmStep eqP) (cand, cnt)).1, ULift.up (xs.foldl (bmStep eqP) (cand, cnt)).2) ∧
      IsSanitizedCand d (xs.foldl (bmStep eqP) (cand, cnt)).1 ∧
      Computability.bitCostExpr F mc
        (.listFoldl (a := .list .poly) xs (cand, ULift.up cnt) bmStepE) ≤
        1 + xs.length * (9 + 2 * bD + 26 * d * (Computability.bitLen d + qBits)) := by
    intro xs; induction xs with
    | nil =>
      intro cand cnt hc _ _
      exact ⟨rfl, hc, by rw [bitCostExpr_listFoldl, listFoldlCost_nil]; simp⟩
    | cons x tl ih =>
      intro cand cnt hcand hxs hbd
      have hx_san := hxs x List.mem_cons_self
      have heq_ev := evalExpr_prog polyListEqProg (R := F) (β := Bool) (cand, x)
      have heq_c := bitCostExpr_prog mc polyListEqProg (R := F) (cand, x)
      rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
        (toSem_list_poly cand).1, (toSem_list_poly x).1, Computability.AlgType.toSem_bool]
        at heq_ev
      rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
        (toSem_list_poly cand).1, (toSem_list_poly x).1] at heq_c
      obtain ⟨hpe_ev, hpe_c⟩ := polyListEqProg_spec mc hd hcand hx_san
      rw [hpe_ev] at heq_ev
      have hb_ev : Computability.evalExpr F (bmStepE (cand, ULift.up cnt) x) =
          ((bmStep eqP (cand, cnt) x).1, ULift.up (bmStep eqP (cand, cnt) x).2) := by
        dsimp only [bmStepE, bmStepExpr, bmStep]
        simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_natLit, evalExpr_natEq,
          evalExpr_ite, evalExpr_pair, evalExpr_natAdd, evalExpr_natSub]
        by_cases hc0 : cnt = 0
        · simp [hc0]
        · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte, heq_ev,
            Equiv.ulift_symm_apply]
          change (if eqP cand x = true then (cand, ULift.up (cnt + 1)) else
            (cand, ULift.up (cnt - 1))) = _
          cases eqP cand x <;> rfl
      have hcnt' : (bmStep eqP (cand, cnt) x).2 + tl.length ≤ cands.length := by
        dsimp [bmStep]; simp only [List.length_cons] at hbd; split_ifs <;> omega
      have hcand' : IsSanitizedCand d (bmStep eqP (cand, cnt) x).1 := by
        dsimp [bmStep]; split_ifs <;> assumption
      obtain ⟨ih_ev, ih_san, ih_c⟩ := ih (bmStep eqP (cand, cnt) x).1
        (bmStep eqP (cand, cnt) x).2 hcand' (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)) hcnt'
      rw [evalExpr_listFoldl, List.foldl_cons, hb_ev, ← evalExpr_listFoldl]
      refine ⟨ih_ev, ih_san, ?_⟩
      rw [bitCostExpr_listFoldl, listFoldlCost_cons, hb_ev]; rw [bitCostExpr_listFoldl] at ih_c
      have hbcnt : Computability.bitLen cnt ≤ bD :=
        Computability.bitLen_mono (by simp only [List.length_cons] at hbd; omega)
      have hb_step : Computability.bitCostExpr F mc (bmStepE (cand, ULift.up cnt) x) ≤
          8 + 2 * bD + 26 * d * (Computability.bitLen d + qBits) := by
        dsimp only [bmStepE, bmStepExpr]
        simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_natLit,
          bitCostExpr_natEq, bitCostExpr_ite, bitCostExpr_pair, bitCostExpr_natAdd,
          bitCostExpr_natSub, evalExpr_fst, evalExpr_snd, evalExpr_natLit, evalExpr_natEq,
          evalExpr_pair, Computability.bitLen_zero, Computability.bitLen_one]
        by_cases hc0 : cnt = 0
        · simp only [hc0, decide_true, ↓reduceIte, Computability.bitLen_zero]; omega
        · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte, heq_ev, heq_c,
            Equiv.ulift_symm_apply]
          have hpe_c' : polyListEqProg.bitCost F mc (cand, x) ≤
              26 * d * (Computability.bitLen d + qBits) := hpe_c
          change 1 + (1 + (1 + (max (Computability.bitLen cnt) 1 + (1 + (1 +
            (polyListEqProg.bitCost F mc (cand, x) + (1 +
              if eqP cand x = true then max (Computability.bitLen cnt) 1 + 1
              else max (Computability.bitLen cnt) 1 + 1))))))) ≤ _
          cases eqP cand x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      simp only [List.length_cons]
      have hmul : (tl.length + 1) * (9 + 2 * bD + 26 * d * (Computability.bitLen d + qBits)) =
          tl.length * (9 + 2 * bD + 26 * d * (Computability.bitLen d + qBits)) +
            (9 + 2 * bD + 26 * d * (Computability.bitLen d + qBits)) := by ring
      rw [hmul]; omega
  obtain ⟨hsf_ev, hsf_c⟩ := hsan_fold cands [] hM
  simp only [List.append_nil] at hsf_ev
  obtain ⟨hbm_ev, hbm_san, hbm_c⟩ := hbm_fold sanList (List.replicate d 1) 0
    (isSanitizedCand_replicate_one d) hsan_ok (by simp [sanList])
  have heval_eq : boyerMooreProg.eval F (cands, (d, 0)) =
      (sanList.foldl (bmStep eqP) (List.replicate d 1, 0)).1 := by
    rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      (toSem_list_list_poly cands).1, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
      Prod.map_apply, Computability.AlgType.toSem_nat, (toSem_list_poly _).2]
    dsimp only [boyerMooreProg]
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_nil]
    simp only [show (Equiv.ulift.symm d : ULift.{u} ℕ) = ULift.up d from rfl]
    rw [evalExpr_letBind, show Computability.AlgExpr.listFoldl cands []
        (fun acc c ↦ .letBind (.pair c (ULift.up d)) fun cd ↦
          .letBind (sanitizeCandProg.expr cd) fun cs ↦ .cons cs acc) =
        .listFoldl (a := .list .poly) cands [] sanStepE from rfl,
      hsf_ev, evalExpr_letBind, evalExpr_listReverse, List.reverse_reverse,
      evalExpr_letBind, evalExpr_polyOne, evalExpr_letBind, evalExpr_listReplicate,
      evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_pair,
      evalExpr_letBind,
      show Computability.AlgExpr.listFoldl sanList (List.replicate d 1, ULift.up 0)
          (bmStepExpr (ULift.up 0)) =
        .listFoldl (a := .list .poly) sanList (List.replicate d 1, ULift.up 0) bmStepE from rfl,
      hbm_ev, evalExpr_fst]
  refine ⟨hsan_ok, heval_eq, heval_eq.symm ▸ hbm_san, ?_⟩
  rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    (toSem_list_list_poly cands).1, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
    Prod.map_apply, Computability.AlgType.toSem_nat]
  dsimp only [boyerMooreProg]
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil]
  simp only [show (Equiv.ulift.symm d : ULift.{u} ℕ) = ULift.up d from rfl]
  rw [bitCostExpr_letBind,
    show Computability.AlgExpr.listFoldl cands []
      (fun acc c ↦ .letBind (.pair c (ULift.up d)) fun cd ↦
        .letBind (sanitizeCandProg.expr cd) fun cs ↦ .cons cs acc) =
      .listFoldl (a := .list .poly) cands [] sanStepE from rfl,
    hsf_ev, bitCostExpr_letBind, bitCostExpr_listReverse, evalExpr_listReverse,
    List.length_reverse, List.length_map, List.reverse_reverse,
    bitCostExpr_letBind, bitCostExpr_polyOne, evalExpr_polyOne,
    bitCostExpr_letBind, bitCostExpr_listReplicate, evalExpr_listReplicate,
    bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind,
    show Computability.AlgExpr.listFoldl sanList (List.replicate d 1, ULift.up 0)
      (bmStepExpr (ULift.up 0)) =
      .listFoldl (a := .list .poly) sanList (List.replicate d 1, ULift.up 0) bmStepE from rfl,
    hbm_ev, bitCostExpr_fst]
  simp only [hcard_q, Computability.bitLen_zero]
  rw [show sanList.length = cands.length from List.length_map _] at hbm_c
  set U := bD + qBits
  have hb_d_U : Computability.bitLen d ≤ bD := Computability.bitLen_mono (by omega)
  have hU_pos : 2 ≤ U := by omega
  have hd_U : d ≤ (d + M) * U :=
    (by omega : d ≤ d + M).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc_U : 1 ≤ (d + M) * U := Nat.mul_pos (by omega) (by omega)
  have hq_U : qBits ≤ (d + M) * U :=
    (Nat.le_mul_of_pos_left qBits hd).trans (Nat.mul_le_mul (by omega : d ≤ d + M) (by omega))
  have hbD_U : bD ≤ (d + M) * U :=
    (Nat.le_mul_of_pos_left bD hd).trans (Nat.mul_le_mul (by omega : d ≤ d + M) (by omega))
  have hsan_ub : cands.length * (3 + 26 * (d + M) * (Computability.bitLen d + qBits)) ≤
      29 * (cands.length * ((d + M) * U)) := by
    have hdm : 26 * ((d + M) * (Computability.bitLen d + qBits)) ≤ 26 * ((d + M) * U) :=
      Nat.mul_le_mul_left 26 (Nat.mul_le_mul_left _ (by omega))
    have h1 : 3 + 26 * (d + M) * (Computability.bitLen d + qBits) ≤ 29 * ((d + M) * U) := by
      rw [mul_assoc (26 : ℕ)]
      exact (Nat.add_le_add (by nlinarith : 3 ≤ 3 * ((d + M) * U)) hdm).trans
        (by ring_nf; exact le_rfl)
    exact (Nat.mul_le_mul_left _ h1).trans (by ring_nf; exact le_rfl)
  have hbm_ub : cands.length * (9 + 2 * bD + 26 * d * (Computability.bitLen d + qBits)) ≤
      37 * (cands.length * ((d + M) * U)) := by
    have hdm : 26 * (d * (Computability.bitLen d + qBits)) ≤ 26 * ((d + M) * U) :=
      Nat.mul_le_mul_left 26 (Nat.mul_le_mul (by omega) (by omega))
    have hbD_2 : 2 * bD ≤ 2 * ((d + M) * U) := Nat.mul_le_mul_left 2 hbD_U
    have h9 : 9 ≤ 9 * ((d + M) * U) := by nlinarith
    have h2 : 9 + 2 * bD + 26 * d * (Computability.bitLen d + qBits) ≤ 37 * ((d + M) * U) := by
      rw [mul_assoc (26 : ℕ)]
      exact (Nat.add_le_add (Nat.add_le_add h9 hbD_2) hdm).trans (by ring_nf; exact le_rfl)
    exact (Nat.mul_le_mul_left _ h2).trans (by ring_nf; exact le_rfl)
  have hc_le_1 : cands.length ≤ cands.length * ((d + M) * U) :=
    Nat.le_mul_of_pos_right _ hc_U
  rw [show 85 * (cands.length + 1) * (d + M) * U =
    85 * (cands.length * ((d + M) * U)) + 85 * ((d + M) * U) by ring]
  omega

/-- Unconditional sanitization invariant and quasi-linear bit-cost bound for `boyerMooreProg`
without requiring any majority assumption on `cands`. -/
theorem boyerMooreProg_isSanitized_and_bitCost_le {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ) (cands : List (List F[X])) {d M : ℕ} (hd : 1 ≤ d)
    (hM : ∀ L ∈ cands, ∀ p ∈ L, p.natDegree ≤ M) :
    IsSanitizedCand d (boyerMooreProg.eval F (cands, (d, 0))) ∧
      boyerMooreProg.bitCost F mc (cands, (d, 0)) ≤
        85 * (cands.length + 1) * (d + M) *
          (Computability.bitLen (d + cands.length + 1) +
            Computability.bitLen (Fintype.card F)) :=
  let h := boyerMooreProg_core mc cands hd hM
  ⟨h.2.2.1, h.2.2.2⟩

/-- Correctness and quasi-linear bit-cost bound for `boyerMooreProg` whenever `ans` is sanitized
for `d` and occurs strictly more than half the time in `cands`. -/
theorem boyerMooreProg_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (cands : List (List F[X])) {d M : ℕ} (hd : 1 ≤ d)
    (hM : ∀ L ∈ cands, ∀ p ∈ L, p.natDegree ≤ M)
    (ans : List F[X]) (hans : IsSanitizedCand d ans)
    (hmaj : cands.length < 2 * (cands.filter (fun L ↦ Computability.propBool (L = ans))).length) :
    boyerMooreProg.eval F (cands, (d, 0)) = ans ∧
      boyerMooreProg.bitCost F mc (cands, (d, 0)) ≤
        85 * (cands.length + 1) * (d + M) *
          (Computability.bitLen (d + cands.length + 1) +
            Computability.bitLen (Fintype.card F)) := by
  classical
  obtain ⟨_, heval_eq, _, hcost⟩ := boyerMooreProg_core mc cands hd hM
  let sanList := cands.map fun c ↦ sanitizeCandProg.eval F (c, d)
  have hsan_maj : sanList.length <
      2 * (sanList.filter (fun L ↦ Computability.propBool (L = ans))).length := by
    have hle : (cands.filter (fun L ↦ Computability.propBool (L = ans))).length ≤
        (sanList.filter (fun L ↦ Computability.propBool (L = ans))).length := by
      have hsub : ∀ xs : List (List F[X]), (∀ L ∈ xs, ∀ p ∈ L, p.natDegree ≤ M) →
          (xs.filter (fun L ↦ Computability.propBool (L = ans))).length ≤
            ((xs.map fun c ↦ sanitizeCandProg.eval F (c, d)).filter
              (fun L ↦ Computability.propBool (L = ans))).length := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons L tl ih =>
          intro htl
          have ih' := ih fun x hx ↦ htl x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, List.filter_cons]
          by_cases hL : L = ans
          · subst hL
            have hev := (sanitizeCandProg_spec mc L hd (htl L List.mem_cons_self)).2.1 hans
            simp [hev, ih']
          · cases Computability.propBool (sanitizeCandProg.eval F (L, d) = ans) <;>
              simp [hL] <;> omega
      exact hsub cands hM
    rw [List.length_map]; omega
  let eqP := fun a b : List F[X] ↦ Computability.propBool (a = b)
  have hbm_gen : ∀ (xs : List (List F[X])) (cand : List F[X]) (cnt : ℕ),
      xs.length + (if cand = ans then 0 else cnt) <
        2 * (xs.filter (fun y ↦ eqP y ans)).length + (if cand = ans then cnt else 0) →
      (xs.foldl (bmStep eqP) (cand, cnt)).1 = ans := by
    intro xs; induction xs with
    | nil =>
      intro cand cnt h
      simp only [List.filter_nil, List.length_nil] at h
      by_cases hc : cand = ans
      · exact hc
      · simp only [hc, ↓reduceIte] at h; omega
    | cons x tl ih =>
      intro cand cnt h
      simp only [List.foldl_cons, bmStep]
      simp only [List.length_cons, List.filter_cons] at h
      by_cases hcnt0 : cnt = 0
      · subst hcnt0; simp only [↓reduceIte]
        apply ih x 1
        by_cases hx : x = ans <;> by_cases hc : cand = ans <;>
          simp only [hx, hc, eqP, Computability.propBool_true, Computability.propBool_false,
            ↓reduceIte, Bool.false_eq_true, List.length_cons] at h ⊢ <;> omega
      · simp only [hcnt0, ↓reduceIte]
        by_cases hceq : eqP cand x = true
        · simp only [hceq, ↓reduceIte]
          have hcx : cand = x := (Computability.propBool_eq_true_iff _).mp hceq
          subst hcx
          apply ih cand (cnt + 1)
          by_cases hc : cand = ans <;>
            simp only [hc, eqP, Computability.propBool_true, Computability.propBool_false,
              ↓reduceIte, Bool.false_eq_true, List.length_cons] at h ⊢ <;> omega
        · simp only [hceq, Bool.false_eq_true, ↓reduceIte]
          have hcx : cand ≠ x := fun he ↦ hceq ((Computability.propBool_eq_true_iff _).mpr he)
          apply ih cand (cnt - 1)
          by_cases hc : cand = ans <;> by_cases hx : x = ans
          · exact absurd (hc.trans hx.symm) hcx
          · simp only [hc, hx, eqP, Computability.propBool_false,
              ↓reduceIte, Bool.false_eq_true] at h ⊢; omega
          · simp only [hc, hx, eqP, Computability.propBool_true,
              ↓reduceIte, List.length_cons] at h ⊢; omega
          · simp only [hc, hx, eqP, Computability.propBool_false,
              ↓reduceIte, Bool.false_eq_true] at h ⊢; omega
  have hbm_ans : (sanList.foldl (bmStep eqP) (List.replicate d 1, 0)).1 = ans := by
    apply hbm_gen sanList (List.replicate d 1) 0
    split_ifs <;> omega
  exact ⟨heval_eq.trans hbm_ans, hcost⟩

end Papers.arxiv_2511_10851
