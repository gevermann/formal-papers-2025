module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh,
   "Cryptographic Strengthening of MST3 cryptosystem via Automorphism Group of Suzuki Function
   Fields", arXiv:2504.07318, https://arxiv.org/abs/2504.07318. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07318.LogarithmicSignature
public import Papers.arxiv_2504_07318.SuzukiGroup

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Proposed $A(P_\infty)$ MST3 Cryptosystem: Formalization and Refutation

This module formalizes the encryption scheme over the Suzuki function field decomposition group
$A(P_\infty)$ from `arXiv:2504.07318` ("Key Generation Stage", "Encryption Stage", "Decryption
Stage", and "Security Analysis", `paper.md:121-199`), together with:

1. Exact algebraic coordinate formulas for Step 11 (`y_1`), Step 14 (`D^{(1)}` and `D^*`),
   Step 16 (`y_2^{(1)}`), and Step 17 (`D^{(2)}` and `y_4^{-1} D^{(2)}`).
2. **Refutations** of the literal decryption claims in Step 14 (`paper.md:173-175`) and
   Step 17 (`paper.md:178-181`): because $f_1$ and $f_2$ are not group homomorphisms on
   $A(P_\infty)$ (and by `SuzukiGroup.lean`, no nontrivial homomorphism $A(P_\infty) \to U(q)$
   exists), the literal ciphertext components $y_3 = f_1(\alpha_1'(R_1))$ and
   $y_4 = f_2(\alpha_2'(R_2))$ fail to cancel the block sums in $D^{(1)}$ and $D^{(2)}$ for valid
   keys over every Suzuki base field $\mathbb{F}_q$ ($q = 2^{2s+1}$, $s \ge 1$).
3. **Unconditional joint non-vacuity** over every $\mathbb{F}_q$ ($s \ge 1$) and concretely on
   $\mathbb{F}_8$ ($s = 1$).
4. **Termwise-product variant**: if $y_3, y_4$ are computed as termwise block products
   $\prod_i f_1(a_{i, j_i})$ and $\prod_i f_2(a_{i, k_i})$ rather than $f_1(\alpha_1'(R_1))$ and
   $f_2(\alpha_2'(R_2))$, Steps 14–18 recover $(R_1, R_2, m)$ identically.
5. **Classical MST3 on the Suzuki $2$-subgroup $U(q)$**: unconditional instantiation of
   `MST3System` on $U(q)$ with `suzukiTwoProj` and $Z(U(q)) \le \ker f$.
6. **Security Analysis search-space cardinalities** (Attacks 1–4, `paper.md:185-196`).
-/

public section

namespace Papers.arxiv_2504_07318

section ListProdHelpers

variable {K : Type*} [Field K] [CharP K 2] {s : ℕ}

private lemma list_prod_a (l : List (SuzukiDecomp K s)) :
    (l.prod.a : K) = (l.map fun g ↦ (g.a : K)).prod := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    simp only [List.prod_cons, List.map_cons, mul_a, Units.val_mul, ih]

private lemma list_prod_suzukiTwo_a (l : List (SuzukiDecomp K s))
    (hl : ∀ g ∈ l, g.a = 1) : l.prod.a = 1 := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    rw [List.prod_cons, mul_a, hl g List.mem_cons_self,
      ih (fun x hx ↦ hl x (List.mem_cons_of_mem g hx)), one_mul]

private lemma list_prod_suzukiTwo_b (l : List (SuzukiDecomp K s))
    (hl : ∀ g ∈ l, g.a = 1) :
    l.prod.b = (l.map SuzukiDecomp.b).sum := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    have hgs : gs.prod.a = 1 :=
      list_prod_suzukiTwo_a gs (fun x hx ↦ hl x (List.mem_cons_of_mem g hx))
    rw [List.prod_cons, mul_b, hgs, Units.val_one, one_mul,
      ih (fun x hx ↦ hl x (List.mem_cons_of_mem g hx)), List.map_cons, List.sum_cons]

private lemma list_prod_thirdCoord (l : List K) :
    (l.map fun c : K ↦ (⟨1, 0, c⟩ : SuzukiDecomp K s)).prod = ⟨1, 0, l.sum⟩ := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.sum_cons]
    have hpos : 2 * suzukiQ0 s ≠ 0 := two_mul_suzukiQ0_ne_zero s
    ext : 1
    · simp
    · simp
    · simp [zero_pow hpos]

private lemma telescoping_raw_prod {G : Type*} [Group G] :
    ∀ {n : ℕ} (t : Fin (n + 1) → G) (u : Fin n → G),
      ((List.finRange n).map fun i ↦ (t i.castSucc)⁻¹ * u i * t i.succ).prod =
        (t 0)⁻¹ * ((List.finRange n).map u).prod * t (Fin.last n)
  | 0, t, _ => by simp [Fin.last]
  | n + 1, t, u => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    simp only [List.map_map, Function.comp_def]
    have hih :=
      telescoping_raw_prod (fun i : Fin (n + 1) ↦ t i.succ) (fun i : Fin n ↦ u i.succ)
    have htail :
        ((List.finRange n).map fun x : Fin n ↦
          (t x.succ.castSucc)⁻¹ * u x.succ * t x.succ.succ).prod =
        (t (0 : Fin (n + 1)).succ)⁻¹ *
          ((List.finRange n).map fun x : Fin n ↦ u x.succ).prod *
          t (Fin.last (n + 1)) := by
      simpa only [Fin.castSucc_succ, Fin.succ_last] using hih
    rw [htail]
    simp [mul_assoc]

private lemma list_finRange_map_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))

private lemma list_finRange_map_prod {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Fin.prod_univ_succ]
    exact congrArg (f 0 * ·) (ih (f ∘ Fin.succ))

end ListProdHelpers

section SuzukiMST3Scheme

/-- Key-generation data for the paper's proposed $A(P_\infty)$ encryption scheme
(Steps 1–5, `paper.md:125-134`). -/
public structure SuzukiMST3Key (K : Type*) (s : ℕ) [Field K] [CharP K 2]
    {s1 s2 : ℕ} (r1 : Fin s1 → ℕ) (r2 : Fin s2 → ℕ) where
  /-- Positivity of block sizes for $\beta_{(1)}, \alpha_{(1)}$. -/
  hr1 : ∀ i, 0 < r1 i
  /-- Positivity of block sizes for $\beta_{(2)}, \alpha_{(2)}$. -/
  hr2 : ∀ i, 0 < r2 i
  /-- Step 1 scalar entries $b_{ij(1)} \in K$ forming $\beta_{(1)} = S(1, b_{ij(1)}, 0)$. -/
  b1 : BlockArray K r1
  /-- $\beta_{(1)}$ is a tame logarithmic signature on the second coordinate $(K, +)$. -/
  b1_bijective :
    Function.Bijective fun x : Fin (∏ i, r1 i) ↦
      ∑ i : Fin s1, b1.entry i ((mixedRadixEquiv hr1).symm x i)
  /-- Step 2 scalar entries $b_{ij(2)} \in K$ forming $\beta_{(2)} = S(1, 0, b_{ij(2)})$. -/
  b2 : BlockArray K r2
  /-- $\beta_{(2)}$ is a tame logarithmic signature on the third coordinate $(K, +)$. -/
  b2_bijective :
    Function.Bijective fun x : Fin (∏ i, r2 i) ↦
      ∑ i : Fin s2, b2.entry i ((mixedRadixEquiv hr2).symm x i)
  /-- Step 3 random cover $\alpha_{(1)}$ in $A(P_\infty)$. -/
  alpha1 : BlockArray (SuzukiDecomp K s) r1
  /-- Step 3 nonvanishing condition $a_{ij(1)_2} \ne 0$. -/
  alpha1_b_ne_zero : ∀ i k, (alpha1.entry i k).b ≠ 0
  /-- Step 3 nonvanishing condition $a_{ij(1)_3} \ne 0$. -/
  alpha1_c_ne_zero : ∀ i k, (alpha1.entry i k).c ≠ 0
  /-- Step 4 random cover $\alpha_{(2)}$ in $A(P_\infty)$. -/
  alpha2 : BlockArray (SuzukiDecomp K s) r2
  /-- Step 4 nonvanishing condition $a_{ij(2)_2} \ne 0$. -/
  alpha2_b_ne_zero : ∀ i k, (alpha2.entry i k).b ≠ 0
  /-- Step 4 nonvanishing condition $a_{ij(2)_3} \ne 0$. -/
  alpha2_c_ne_zero : ∀ i k, (alpha2.entry i k).c ≠ 0
  /-- Step 5 first masking sequence $t_{0(1)}, \dots, t_{s(1)(1)} \in A(P_\infty)$. -/
  t1 : Fin (s1 + 1) → SuzukiDecomp K s
  /-- Step 5 nonvanishing condition $t_{i(1)_2} \ne 0$ (implies $t_{i(1)} \notin Z$). -/
  t1_b_ne_zero : ∀ i, (t1 i).b ≠ 0
  /-- Step 5 second masking sequence $t_{0(2)}, \dots, t_{s(2)(2)} \in A(P_\infty)$. -/
  t2 : Fin (s2 + 1) → SuzukiDecomp K s
  /-- Step 5 nonvanishing condition $t_{i(2)_2} \ne 0$ (implies $t_{i(2)} \notin Z$). -/
  t2_b_ne_zero : ∀ i, (t2 i).b ≠ 0
  /-- Step 5 gluing condition $t_{s(1)(1)} = t_{0(2)}$ (`paper.md:133`). -/
  t_glue : t1 (Fin.last s1) = t2 0

/-- Ciphertext tuple $(y_1, y_2, y_3, y_4) \in A(P_\infty)^4$ (`paper.md:145, 167`). -/
@[ext]
public structure SuzukiMST3Ciphertext (K : Type*) (s : ℕ) [Field K] where
  /-- Masked message component $y_1 = \alpha_1'(R_1) \alpha_2'(R_2) m$. -/
  y1 : SuzukiDecomp K s
  /-- Randomness commitment component $y_2 = \gamma_1'(R_1) \gamma_2'(R_2)$. -/
  y2 : SuzukiDecomp K s
  /-- First auxiliary component $y_3 = f_1(\alpha_1'(R_1))$. -/
  y3 : SuzukiDecomp K s
  /-- Second auxiliary component $y_4 = f_2(\alpha_2'(R_2))$. -/
  y4 : SuzukiDecomp K s

variable {K : Type*} [Field K] [CharP K 2] {s s1 s2 : ℕ} {r1 : Fin s1 → ℕ} {r2 : Fin s2 → ℕ}

/-- Embedded Step 1 block array $\beta_{(1)} = S(1, b_{ij(1)}, 0)$ (`paper.md:125`). -/
public def SuzukiMST3Key.beta1 (key : SuzukiMST3Key K s r1 r2) :
    BlockArray (SuzukiDecomp K s) r1 where
  entry i k := ⟨1, key.b1.entry i k, 0⟩

/-- Embedded Step 2 block array $\beta_{(2)} = S(1, 0, b_{ij(2)})$ (`paper.md:127`). -/
public def SuzukiMST3Key.beta2 (key : SuzukiMST3Key K s r1 r2) :
    BlockArray (SuzukiDecomp K s) r2 where
  entry i k := ⟨1, 0, key.b2.entry i k⟩

/-- Additive sum $\beta_{(1)}(R_1) = \sum_{i=1}^{s(1)} b_{i, j_i, (1)} \in K$. -/
public def SuzukiMST3Key.beta1Sum (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) : K :=
  ∑ i : Fin s1, key.b1.entry i ((mixedRadixEquiv key.hr1).symm R1 i)

/-- Additive sum $\beta_{(2)}(R_2) = \sum_{i=1}^{s(2)} b_{i, k_i, (2)} \in K$. -/
public def SuzukiMST3Key.beta2Sum (key : SuzukiMST3Key K s r1 r2)
    (R2 : Fin (∏ i, r2 i)) : K :=
  ∑ i : Fin s2, key.b2.entry i ((mixedRadixEquiv key.hr2).symm R2 i)

/-- Equivalence $\mathrm{Fin}(\prod r_{1}) \simeq K$ induced by $\beta_{(1)}$. -/
public noncomputable def SuzukiMST3Key.beta1Equiv (key : SuzukiMST3Key K s r1 r2) :
    Fin (∏ i, r1 i) ≃ K :=
  Equiv.ofBijective key.beta1Sum key.b1_bijective

/-- Equivalence $\mathrm{Fin}(\prod r_{2}) \simeq K$ induced by $\beta_{(2)}$. -/
public noncomputable def SuzukiMST3Key.beta2Equiv (key : SuzukiMST3Key K s r1 r2) :
    Fin (∏ i, r2 i) ≃ K :=
  Equiv.ofBijective key.beta2Sum key.b2_bijective

/-- $\beta_{(1)}'(R_1)$ lies in $U(q)$ with second coordinate `key.beta1Sum R1`. -/
public theorem SuzukiMST3Key.eval_beta1_coords (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) :
    (key.beta1.eval key.hr1 R1).a = 1 ∧ (key.beta1.eval key.hr1 R1).b = key.beta1Sum R1 := by
  let j := (mixedRadixEquiv key.hr1).symm R1
  have hl : ∀ g ∈ (List.finRange s1).map fun i ↦ key.beta1.entry i (j i), g.a = 1 := by
    intro g hg
    simp only [List.mem_map] at hg
    rcases hg with ⟨i, _, rfl⟩
    rfl
  rw [BlockArray.eval_eq_list_prod]
  refine ⟨list_prod_suzukiTwo_a _ hl, ?_⟩
  rw [list_prod_suzukiTwo_b _ hl, List.map_map]
  exact list_finRange_map_sum fun i ↦ key.b1.entry i (j i)

/-- $\beta_{(2)}'(R_2) = S(1, 0, \beta_{(2)}(R_2))$. -/
public theorem SuzukiMST3Key.eval_beta2_eq (key : SuzukiMST3Key K s r1 r2)
    (R2 : Fin (∏ i, r2 i)) :
    key.beta2.eval key.hr2 R2 = ⟨1, 0, key.beta2Sum R2⟩ := by
  let j := (mixedRadixEquiv key.hr2).symm R2
  rw [BlockArray.eval_eq_list_prod]
  have hmap :
      ((List.finRange s2).map fun i ↦ key.beta2.entry i (j i)) =
        ((List.finRange s2).map fun i ↦ key.b2.entry i (j i)).map
          fun c : K ↦ (⟨1, 0, c⟩ : SuzukiDecomp K s) := by
    rw [List.map_map]
    rfl
  rw [hmap, list_prod_thirdCoord, list_finRange_map_sum]
  rfl

/-- Step 7 public block array $\gamma_{(1)}$ (`paper.md:136`):
$h_{ij(1)} = t_{(i-1)(1)}^{-1} f_1(a_{ij(1)}) b_{ij(1)} t_{i(1)}$. -/
public def SuzukiMST3Key.gamma1 (key : SuzukiMST3Key K s r1 r2) :
    BlockArray (SuzukiDecomp K s) r1 where
  entry i k :=
    (key.t1 i.castSucc)⁻¹ *
      (paperF1 (key.alpha1.entry i k) * key.beta1.entry i k) * key.t1 i.succ

/-- Step 9 public block array $\gamma_{(2)}$ (`paper.md:139`):
$h_{ij(2)} = t_{(i-1)(2)}^{-1} f_2(a_{ij(2)}) b_{ij(2)} t_{i(2)}$. -/
public def SuzukiMST3Key.gamma2 (key : SuzukiMST3Key K s r1 r2) :
    BlockArray (SuzukiDecomp K s) r2 where
  entry i k :=
    (key.t2 i.castSucc)⁻¹ *
      (paperF2 (key.alpha2.entry i k) * key.beta2.entry i k) * key.t2 i.succ

/-- Steps 10–13 literal encryption map (`paper.md:147-167`). -/
public def SuzukiMST3Key.encrypt (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    SuzukiMST3Ciphertext K s where
  y1 := key.alpha1.eval key.hr1 R1 * key.alpha2.eval key.hr2 R2 * m
  y2 := key.gamma1.eval key.hr1 R1 * key.gamma2.eval key.hr2 R2
  y3 := paperF1 (key.alpha1.eval key.hr1 R1)
  y4 := paperF2 (key.alpha2.eval key.hr2 R2)

/-- Step 11 explicit coordinate expansion (`paper.md:151-153`). -/
public theorem SuzukiMST3Key.step11_y1_coords (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    let g1 := key.alpha1.eval key.hr1 R1
    let g2 := key.alpha2.eval key.hr2 R2
    let ct := key.encrypt R1 R2 m
    (g1 * g2).a = g1.a * g2.a ∧
    (g1 * g2).b = (g2.a : K) * g1.b + g2.b ∧
    (g1 * g2).c =
      (g2.a : K) ^ (2 * suzukiQ0 s + 1) * g1.c +
        (g2.a : K) * g2.b ^ (2 * suzukiQ0 s) * g1.b + g2.c ∧
    (ct.y1.a : K) = (g1.a : K) * (g2.a : K) * (m.a : K) ∧
    ct.y1.b = ((g2.a : K) * g1.b + g2.b) * (m.a : K) + m.b := by
  dsimp only [SuzukiMST3Key.encrypt]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp
  · simp only [mul_b]
    ring

/-- Step 14 first expression $D^{(1)} = t_{0(1)} \cdot y_2 \cdot t_{s(2)}^{-1}$ (`paper.md:173`). -/
public def SuzukiMST3Key.step14D1 (key : SuzukiMST3Key K s r1 r2)
    (ct : SuzukiMST3Ciphertext K s) : SuzukiDecomp K s :=
  key.t1 0 * ct.y2 * (key.t2 (Fin.last s2))⁻¹

/-- Step 14 second expression $D^* = y_3^{-1} \cdot D^{(1)}$ (`paper.md:173`). -/
public def SuzukiMST3Key.step14DStar (key : SuzukiMST3Key K s r1 r2)
    (ct : SuzukiMST3Ciphertext K s) : SuzukiDecomp K s :=
  ct.y3⁻¹ * key.step14D1 ct

/-- Step 16 removal of $\gamma_1'(R_1)$: $y_2^{(1)} = \gamma_1'(R_1)^{-1} \cdot y_2$
(`paper.md:177`). -/
public def SuzukiMST3Key.step16Y2Prime (key : SuzukiMST3Key K s r1 r2)
    (ct : SuzukiMST3Ciphertext K s) (R1 : Fin (∏ i, r1 i)) : SuzukiDecomp K s :=
  (key.gamma1.eval key.hr1 R1)⁻¹ * ct.y2

/-- Step 17 first expression $D^{(2)} = t_{0(2)} \cdot y_2^{(1)} \cdot t_{s(2)}^{-1}$
(`paper.md:179`). -/
public def SuzukiMST3Key.step17D2 (key : SuzukiMST3Key K s r1 r2)
    (ct : SuzukiMST3Ciphertext K s) (R1 : Fin (∏ i, r1 i)) : SuzukiDecomp K s :=
  key.t2 0 * key.step16Y2Prime ct R1 * (key.t2 (Fin.last s2))⁻¹

/-- Step 17 second expression $y_4^{-1} \cdot D^{(2)}$ (`paper.md:179`). -/
public def SuzukiMST3Key.step17D2Star (key : SuzukiMST3Key K s r1 r2)
    (ct : SuzukiMST3Ciphertext K s) (R1 : Fin (∏ i, r1 i)) : SuzukiDecomp K s :=
  ct.y4⁻¹ * key.step17D2 ct R1

/-- Exact telescoping identity for $\gamma_1'(R_1)$. -/
public theorem SuzukiMST3Key.eval_gamma1 (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) :
    let j1 := (mixedRadixEquiv key.hr1).symm R1
    key.gamma1.eval key.hr1 R1 =
      (key.t1 0)⁻¹ *
        ((List.finRange s1).map fun i ↦
          paperF1 (key.alpha1.entry i (j1 i)) * key.beta1.entry i (j1 i)).prod *
        key.t1 (Fin.last s1) := by
  dsimp only
  rw [BlockArray.eval_eq_list_prod]
  exact telescoping_raw_prod key.t1
    (fun i ↦ paperF1 (key.alpha1.entry i ((mixedRadixEquiv key.hr1).symm R1 i)) *
      key.beta1.entry i ((mixedRadixEquiv key.hr1).symm R1 i))

/-- Exact telescoping identity for $\gamma_2'(R_2)$. -/
public theorem SuzukiMST3Key.eval_gamma2 (key : SuzukiMST3Key K s r1 r2)
    (R2 : Fin (∏ i, r2 i)) :
    let j2 := (mixedRadixEquiv key.hr2).symm R2
    key.gamma2.eval key.hr2 R2 =
      (key.t2 0)⁻¹ *
        ⟨1, 0, (∑ i : Fin s2, (key.alpha2.entry i (j2 i)).b) + key.beta2Sum R2⟩ *
        key.t2 (Fin.last s2) := by
  dsimp only
  let j2 := (mixedRadixEquiv key.hr2).symm R2
  rw [BlockArray.eval_eq_list_prod]
  have htel := telescoping_raw_prod key.t2
    (fun i ↦ paperF2 (key.alpha2.entry i (j2 i)) * key.beta2.entry i (j2 i))
  rw [show ((List.finRange s2).map fun i ↦ key.gamma2.entry i (j2 i)) =
      (List.finRange s2).map fun i ↦
        (key.t2 i.castSucc)⁻¹ * (paperF2 (key.alpha2.entry i (j2 i)) * key.beta2.entry i (j2 i)) *
          key.t2 i.succ from rfl, htel]
  have hinner :
      ((List.finRange s2).map fun i ↦
          paperF2 (key.alpha2.entry i (j2 i)) * key.beta2.entry i (j2 i)).prod =
        ⟨1, 0, (∑ i : Fin s2, (key.alpha2.entry i (j2 i)).b) + key.beta2Sum R2⟩ := by
    have hstep :
        (fun i : Fin s2 ↦ paperF2 (key.alpha2.entry i (j2 i)) * key.beta2.entry i (j2 i)) =
          fun i : Fin s2 ↦
            (⟨1, 0, (key.alpha2.entry i (j2 i)).b + key.b2.entry i (j2 i)⟩ :
              SuzukiDecomp K s) := by
      funext i
      have hpos : 2 * suzukiQ0 s ≠ 0 := two_mul_suzukiQ0_ne_zero s
      ext : 1
      · simp [SuzukiMST3Key.beta2]
      · simp [SuzukiMST3Key.beta2]
      · simp [SuzukiMST3Key.beta2, zero_pow hpos]
    rw [hstep]
    have hmap :
        ((List.finRange s2).map fun i : Fin s2 ↦
            (⟨1, 0, (key.alpha2.entry i (j2 i)).b + key.b2.entry i (j2 i)⟩ : SuzukiDecomp K s)) =
          ((List.finRange s2).map fun i : Fin s2 ↦
            (key.alpha2.entry i (j2 i)).b + key.b2.entry i (j2 i)).map
            fun c : K ↦ (⟨1, 0, c⟩ : SuzukiDecomp K s) := by
      rw [List.map_map]
      rfl
    rw [hmap, list_prod_thirdCoord, list_finRange_map_sum, Finset.sum_add_distrib]
    rfl
  rw [hinner]

/-- Exact Step 14 coordinates for $D^{(1)}(R_1, R_2)$ (`paper.md:173`):
$D^{(1)}$ has first coordinate $1$ and second coordinate
$\sum_{i} a_{i, j_i, (1)_1} + \beta_{(1)}(R_1)$. -/
public theorem SuzukiMST3Key.step14D1_coords (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    let j1 := (mixedRadixEquiv key.hr1).symm R1
    let D1 := key.step14D1 (key.encrypt R1 R2 m)
    D1.a = 1 ∧
      D1.b = (∑ i : Fin s1, ((key.alpha1.entry i (j1 i)).a : K)) + key.beta1Sum R1 := by
  let j1 := (mixedRadixEquiv key.hr1).symm R1
  let j2 := (mixedRadixEquiv key.hr2).symm R2
  let P1 : SuzukiDecomp K s :=
    ((List.finRange s1).map fun i ↦
      paperF1 (key.alpha1.entry i (j1 i)) * key.beta1.entry i (j1 i)).prod
  let P2 : SuzukiDecomp K s :=
    ⟨1, 0, (∑ i : Fin s2, (key.alpha2.entry i (j2 i)).b) + key.beta2Sum R2⟩
  have hD1 : key.step14D1 (key.encrypt R1 R2 m) = P1 * P2 := by
    simp only [SuzukiMST3Key.step14D1, SuzukiMST3Key.encrypt, key.eval_gamma1 R1,
      key.eval_gamma2 R2, key.t_glue]
    dsimp only [P1, P2, j1, j2]
    group
  have hP1_list :
      ∀ g ∈ (List.finRange s1).map fun i ↦
        paperF1 (key.alpha1.entry i (j1 i)) * key.beta1.entry i (j1 i), g.a = 1 := by
    intro g hg
    simp only [List.mem_map] at hg
    rcases hg with ⟨i, _, rfl⟩
    simp [SuzukiMST3Key.beta1]
  have hP1_a : P1.a = 1 := list_prod_suzukiTwo_a _ hP1_list
  have hP1_b : P1.b = (∑ i : Fin s1, ((key.alpha1.entry i (j1 i)).a : K)) + key.beta1Sum R1 := by
    rw [list_prod_suzukiTwo_b _ hP1_list, List.map_map]
    have hfun :
        (SuzukiDecomp.b ∘ fun i : Fin s1 ↦
            paperF1 (key.alpha1.entry i (j1 i)) * key.beta1.entry i (j1 i)) =
          fun i : Fin s1 ↦ ((key.alpha1.entry i (j1 i)).a : K) + key.b1.entry i (j1 i) := by
      funext i
      simp [SuzukiMST3Key.beta1]
    rw [hfun, list_finRange_map_sum, Finset.sum_add_distrib]
    rfl
  dsimp only
  rw [hD1]
  refine ⟨?_, ?_⟩
  · simp [hP1_a, P2]
  · simp [hP1_b, P2, j1]

/-- Exact Step 14 discrepancy formula (`paper.md:173`): the second coordinate of
$D^*(R) = y_3^{-1} D^{(1)}(R_1, R_2)$ equals
$\left(\prod_i a_{i, j_i, (1)_1}\right) + \left(\sum_i a_{i, j_i, (1)_1}\right) + \beta_{(1)}(R_1)$,
which equals $\beta_{(1)}(R_1)$ iff the product of the first coordinates equals their sum. -/
public theorem SuzukiMST3Key.step14DStar_b (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    let j1 := (mixedRadixEquiv key.hr1).symm R1
    (key.step14DStar (key.encrypt R1 R2 m)).b =
      (∏ i : Fin s1, ((key.alpha1.entry i (j1 i)).a : K)) +
        (∑ i : Fin s1, ((key.alpha1.entry i (j1 i)).a : K)) +
        key.beta1Sum R1 := by
  dsimp only
  let j1 := (mixedRadixEquiv key.hr1).symm R1
  obtain ⟨hD1a, hD1b⟩ := key.step14D1_coords R1 R2 m
  have hy3_a : (key.encrypt R1 R2 m).y3.a = 1 := rfl
  have hy3_b : (key.encrypt R1 R2 m).y3.b =
      ∏ i : Fin s1, ((key.alpha1.entry i (j1 i)).a : K) := by
    simp only [SuzukiMST3Key.encrypt, paperF1_b, BlockArray.eval_eq_list_prod]
    rw [list_prod_a, List.map_map]
    exact list_finRange_map_prod fun i ↦ ((key.alpha1.entry i (j1 i)).a : K)
  simp only [SuzukiMST3Key.step14DStar, mul_b, hD1a, hD1b, inv_b, hy3_a, hy3_b,
    inv_one, Units.val_one, one_mul, j1]
  rw [add_assoc]

/-- Exact necessary and sufficient condition for literal Step 14 to recover $\beta_{(1)}(R_1)$. -/
public theorem SuzukiMST3Key.step14DStar_b_eq_iff (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    let j1 := (mixedRadixEquiv key.hr1).symm R1
    (key.step14DStar (key.encrypt R1 R2 m)).b = key.beta1Sum R1 ↔
      (∏ i : Fin s1, ((key.alpha1.entry i (j1 i)).a : K)) =
        (∑ i : Fin s1, ((key.alpha1.entry i (j1 i)).a : K)) := by
  dsimp only
  rw [key.step14DStar_b R1 R2 m]
  set P : K := ∏ i : Fin s1, ((key.alpha1.entry i ((mixedRadixEquiv key.hr1).symm R1 i)).a : K)
  set S : K := ∑ i : Fin s1, ((key.alpha1.entry i ((mixedRadixEquiv key.hr1).symm R1 i)).a : K)
  constructor
  · intro h
    have h0 : P + S = 0 := add_right_cancel (by simpa only [zero_add] using h)
    have h1 := congrArg (fun x : K ↦ x + S) h0
    simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using h1
  · intro h
    change P = S at h
    rw [h, CharTwo.add_self_eq_zero, zero_add]

/-- Step 16 cancellation (`paper.md:177`): given the true $R_1$,
$y_2^{(1)} = \gamma_1'(R_1)^{-1} y_2 = \gamma_2'(R_2)$. -/
public theorem SuzukiMST3Key.step16Y2Prime_eq (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    key.step16Y2Prime (key.encrypt R1 R2 m) R1 = key.gamma2.eval key.hr2 R2 := by
  simp [SuzukiMST3Key.step16Y2Prime, SuzukiMST3Key.encrypt]

/-- Exact Step 17 formula for $D^{(2)}(R_2)$ (`paper.md:179`). -/
public theorem SuzukiMST3Key.step17D2_eq (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    let j2 := (mixedRadixEquiv key.hr2).symm R2
    key.step17D2 (key.encrypt R1 R2 m) R1 =
      ⟨1, 0, (∑ i : Fin s2, (key.alpha2.entry i (j2 i)).b) + key.beta2Sum R2⟩ := by
  simp only [SuzukiMST3Key.step17D2, key.step16Y2Prime_eq R1 R2 m, key.eval_gamma2 R2]
  group

/-- Exact Step 17 discrepancy formula (`paper.md:179`):
$y_4^{-1} D^{(2)}(R_2) = S\left(1, 0, (\alpha_2'(R_2)).b + \sum_i a_{i, k_i, (2)_2} +
\beta_{(2)}(R_2)\right)$. -/
public theorem SuzukiMST3Key.step17D2Star_eq (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    let j2 := (mixedRadixEquiv key.hr2).symm R2
    key.step17D2Star (key.encrypt R1 R2 m) R1 =
      ⟨1, 0, (key.alpha2.eval key.hr2 R2).b +
        (∑ i : Fin s2, (key.alpha2.entry i (j2 i)).b) + key.beta2Sum R2⟩ := by
  dsimp only
  rw [SuzukiMST3Key.step17D2Star, key.step17D2_eq R1 R2 m]
  simp only [SuzukiMST3Key.encrypt]
  have hpos : 2 * suzukiQ0 s ≠ 0 := two_mul_suzukiQ0_ne_zero s
  ext : 1
  · simp
  · simp
  · simp only [mul_c, inv_c, paperF2_a, paperF2_b, paperF2_c, inv_one, Units.val_one, one_pow,
      one_mul, mul_zero, zero_mul, zero_pow hpos, zero_pow (Nat.succ_ne_zero _), zero_add,
      add_zero]
    ring

/-- Positive special case of Step 17: if every entry of $\alpha_{(2)}$ lies in $U(q)$ (`a = 1`),
then $f_2$ acts homomorphically on $\alpha_{(2)}$ and Step 17 recovers
$S(1, 0, \beta_{(2)}(R_2))$. -/
public theorem SuzukiMST3Key.step17D2Star_eq_of_alpha2_in_suzukiTwoSubgroup
    (key : SuzukiMST3Key K s r1 r2) (hU : ∀ i k, (key.alpha2.entry i k).a = 1)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    key.step17D2Star (key.encrypt R1 R2 m) R1 = ⟨1, 0, key.beta2Sum R2⟩ := by
  rw [key.step17D2Star_eq R1 R2 m]
  let j2 := (mixedRadixEquiv key.hr2).symm R2
  have hb_eq : (key.alpha2.eval key.hr2 R2).b = ∑ i : Fin s2, (key.alpha2.entry i (j2 i)).b := by
    rw [BlockArray.eval_eq_list_prod]
    rw [list_prod_suzukiTwo_b]
    · rw [List.map_map]
      exact list_finRange_map_sum fun i ↦ (key.alpha2.entry i (j2 i)).b
    · intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨i, _, rfl⟩
      exact hU i (j2 i)
  rw [hb_eq, CharTwo.add_self_eq_zero, zero_add]

/-! ### Termwise-Product Repaired Variant of Steps 13–18 -/

/-- Termwise-product encryption variant replacing $y_3 = f_1(\alpha_1'(R_1))$ and
$y_4 = f_2(\alpha_2'(R_2))$ by the termwise products $\prod_i f_1(a_{i, j_i})$ and
$\prod_i f_2(a_{i, k_i})$. -/
public def SuzukiMST3Key.encryptTermwise (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    SuzukiMST3Ciphertext K s where
  y1 := key.alpha1.eval key.hr1 R1 * key.alpha2.eval key.hr2 R2 * m
  y2 := key.gamma1.eval key.hr1 R1 * key.gamma2.eval key.hr2 R2
  y3 :=
    let j1 := (mixedRadixEquiv key.hr1).symm R1
    ((List.finRange s1).map fun i ↦ paperF1 (key.alpha1.entry i (j1 i))).prod
  y4 :=
    let j2 := (mixedRadixEquiv key.hr2).symm R2
    ((List.finRange s2).map fun i ↦ paperF2 (key.alpha2.entry i (j2 i))).prod

/-- Decryption map following Steps 14–18 (`paper.md:173-181`). -/
public noncomputable def SuzukiMST3Key.decrypt (key : SuzukiMST3Key K s r1 r2)
    (ct : SuzukiMST3Ciphertext K s) :
    Fin (∏ i, r1 i) × Fin (∏ i, r2 i) × SuzukiDecomp K s :=
  let R1 := key.beta1Equiv.symm (key.step14DStar ct).b
  let R2 := key.beta2Equiv.symm (key.step17D2Star ct R1).c
  let m := (key.alpha1.eval key.hr1 R1 * key.alpha2.eval key.hr2 R2)⁻¹ * ct.y1
  (R1, R2, m)

/-- Correctness of the termwise-product variant: when $y_3, y_4$ are formed termwise, Steps 14–18
recover $(R_1, R_2, m)$ identically for every key, randomness, and message. -/
public theorem SuzukiMST3Key.decrypt_encryptTermwise (key : SuzukiMST3Key K s r1 r2)
    (R1 : Fin (∏ i, r1 i)) (R2 : Fin (∏ i, r2 i)) (m : SuzukiDecomp K s) :
    key.decrypt (key.encryptTermwise R1 R2 m) = (R1, R2, m) := by
  let ct := key.encryptTermwise R1 R2 m
  let j1 := (mixedRadixEquiv key.hr1).symm R1
  let j2 := (mixedRadixEquiv key.hr2).symm R2
  have hD1_eq : key.step14D1 ct = key.step14D1 (key.encrypt R1 R2 m) := rfl
  obtain ⟨hD1a, hD1b⟩ := key.step14D1_coords R1 R2 m
  rw [← hD1_eq] at hD1a hD1b
  have hy3_list :
      ∀ g ∈ (List.finRange s1).map fun i ↦ paperF1 (key.alpha1.entry i (j1 i)), g.a = 1 := by
    intro g hg
    simp only [List.mem_map] at hg
    rcases hg with ⟨i, _, rfl⟩
    rfl
  have hy3_a : ct.y3.a = 1 := list_prod_suzukiTwo_a _ hy3_list
  have hy3_b : ct.y3.b = ∑ i : Fin s1, ((key.alpha1.entry i (j1 i)).a : K) := by
    change ((List.finRange s1).map fun i ↦ paperF1 (key.alpha1.entry i (j1 i))).prod.b = _
    rw [list_prod_suzukiTwo_b _ hy3_list, List.map_map]
    exact list_finRange_map_sum fun i ↦ ((key.alpha1.entry i (j1 i)).a : K)
  have hR1_coord : (key.step14DStar ct).b = key.beta1Sum R1 := by
    simp only [SuzukiMST3Key.step14DStar, mul_b, hD1a, hD1b, inv_b, hy3_a, hy3_b,
      inv_one, Units.val_one, one_mul]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hR1 : key.beta1Equiv.symm (key.step14DStar ct).b = R1 := by
    rw [hR1_coord]
    exact key.beta1Equiv.symm_apply_apply R1
  have hD2_eq : key.step17D2 ct R1 = key.step17D2 (key.encrypt R1 R2 m) R1 := rfl
  have hD2 := key.step17D2_eq R1 R2 m
  rw [← hD2_eq] at hD2
  have hy4_eq : ct.y4 = ⟨1, 0, ∑ i : Fin s2, (key.alpha2.entry i (j2 i)).b⟩ := by
    change ((List.finRange s2).map fun i ↦ paperF2 (key.alpha2.entry i (j2 i))).prod = _
    have hmap :
        ((List.finRange s2).map fun i ↦ paperF2 (key.alpha2.entry i (j2 i))) =
          ((List.finRange s2).map fun i ↦ (key.alpha2.entry i (j2 i)).b).map
            fun c : K ↦ (⟨1, 0, c⟩ : SuzukiDecomp K s) := by
      rw [List.map_map]
      rfl
    rw [hmap, list_prod_thirdCoord, list_finRange_map_sum]
  have hR2_coord : (key.step17D2Star ct R1).c = key.beta2Sum R2 := by
    simp only [SuzukiMST3Key.step17D2Star, hD2, hy4_eq]
    have hpos : 2 * suzukiQ0 s ≠ 0 := two_mul_suzukiQ0_ne_zero s
    simp only [mul_c, inv_c, inv_one, Units.val_one, one_pow, one_mul, mul_zero, zero_mul,
      zero_pow hpos, zero_pow (Nat.succ_ne_zero _), zero_add, add_zero, j2]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hR2 : key.beta2Equiv.symm (key.step17D2Star ct R1).c = R2 := by
    rw [hR2_coord]
    exact key.beta2Equiv.symm_apply_apply R2
  change key.decrypt ct = (R1, R2, m)
  dsimp only [SuzukiMST3Key.decrypt]
  rw [hR1, hR2]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only [ct, SuzukiMST3Key.encryptTermwise]
  group

end SuzukiMST3Scheme

section RefutationAndWitnesses

private lemma finrank_zmod2_of_card_suzukiQ {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {s : ℕ} (hcard : Fintype.card K = suzukiQ s) :
    let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
    Module.finrank (ZMod 2) K = 2 * s + 1 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hpow : Fintype.card K = (Fintype.card (ZMod 2)) ^ Module.finrank (ZMod 2) K := by
    rw [Fintype.card_congr (Module.finBasis (ZMod 2) K).equivFun.toEquiv, Fintype.card_fun,
      Fintype.card_fin]
  rw [ZMod.card, hcard] at hpow
  exact (Nat.pow_right_injective (by decide : 1 < 2) hpow).symm

private noncomputable def binaryAdditiveBlockArray {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {s : ℕ} (hcard : Fintype.card K = suzukiQ s) :
    { b : BlockArray K (fun _ : Fin (2 * s + 1) ↦ 2) //
      Function.Bijective fun x : Fin (∏ _ : Fin (2 * s + 1), 2) ↦
        ∑ i : Fin (2 * s + 1),
          b.entry i ((mixedRadixEquiv (fun _ : Fin (2 * s +
            1) ↦ (by decide : 0 < 2))).symm x i) } := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hdim : Module.finrank (ZMod 2) K = 2 * s + 1 := finrank_zmod2_of_card_suzukiQ hcard
  let basis : Module.Basis (Fin (2 * s + 1)) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hdim)
  let b : BlockArray K (fun _ : Fin (2 * s + 1) ↦ 2) :=
    ⟨fun i k ↦ if k = 0 then 0 else basis i⟩
  refine ⟨b, ?_⟩
  let hr : ∀ _ : Fin (2 * s + 1), 0 < 2 := fun _ ↦ by decide
  let eFin2 : Fin 2 ≃ ZMod 2 :=
    { toFun := fun k ↦ if k = 0 then 0 else 1
      invFun := fun z ↦ if z = 0 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun z ↦ by fin_cases z <;> rfl }
  let eCoord : (Fin (2 * s + 1) → Fin 2) ≃ (Fin (2 * s + 1) → ZMod 2) :=
    Equiv.piCongrRight fun _ ↦ eFin2
  have hcomp :
      (fun x : Fin (∏ _ : Fin (2 * s + 1), 2) ↦
          ∑ i : Fin (2 * s + 1), b.entry i ((mixedRadixEquiv hr).symm x i)) =
        basis.equivFun.symm ∘ eCoord ∘ (mixedRadixEquiv hr).symm := by
    funext x
    simp only [Function.comp_apply, Module.Basis.equivFun_symm_apply, eCoord, Equiv.piCongrRight,
      eFin2, b]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h0 : (mixedRadixEquiv hr).symm x i = 0 <;> simp [h0]
  rw [hcomp]
  exact basis.equivFun.symm.bijective.comp
    (eCoord.bijective.comp (mixedRadixEquiv hr).symm.bijective)

/-- **Refutation of Steps 14 and 17** (`paper.md:173-181`) with universal joint non-vacuity:
for every $s \ge 1$ and every finite field $K = \mathbb{F}_q$ ($q = 2^{2s+1}$), there exists a
valid `SuzukiMST3Key` satisfying every requirement of Steps 1–9 (with block type $(2, \dots, 2)$
of length $2s+1$ and product $q$) such that for **every** randomness pair $(R_1, R_2)$ and
**every** message $m \in A(P_\infty)$:
1. Literal Step 14 fails: $(y_3^{-1} D^{(1)}(R_1, R_2)).b \ne \beta_{(1)}(R_1)$ (hence Step 15
   recovers the wrong $R_1$).
2. Literal Step 17 fails even given the true $R_1$:
   $y_4^{-1} D^{(2)}(R_2) \ne S(1, 0, \beta_{(2)}(R_2))$. -/
public theorem refute_suzukiMST3_step14_and_step17 {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    ∃ key : SuzukiMST3Key K s (fun _ : Fin (2 * s + 1) ↦ 2) (fun _ : Fin (2 * s + 1) ↦ 2),
      ∀ (R1 : Fin (∏ _ : Fin (2 * s + 1), 2))
        (R2 : Fin (∏ _ : Fin (2 * s + 1), 2))
        (m : SuzukiDecomp K s),
        (key.step14DStar (key.encrypt R1 R2 m)).b ≠ key.beta1Sum R1 ∧
        key.step17D2Star (key.encrypt R1 R2 m) R1 ≠ ⟨1, 0, key.beta2Sum R2⟩ ∧
        key.decrypt (key.encrypt R1 R2 m) ≠ (R1, R2, m) := by
  obtain ⟨u, hu0, hu1⟩ := exists_ne_zero_ne_one hs hcard
  let uUnit : Kˣ := Units.mk0 u hu0
  obtain ⟨b, hb⟩ := binaryAdditiveBlockArray (K := K) (s := s) hcard
  let n : ℕ := 2 * s + 1
  have h0_lt : 0 < n := by omega
  have h1_lt : 1 < n := by omega
  let alpha1 : BlockArray (SuzukiDecomp K s) (fun _ : Fin n ↦ 2) :=
    ⟨fun i _ ↦ if i.val = 0 ∨ i.val = 1 then ⟨uUnit, 1, 1⟩ else ⟨1, 1, 1⟩⟩
  let alpha2 : BlockArray (SuzukiDecomp K s) (fun _ : Fin n ↦ 2) :=
    ⟨fun i _ ↦ if i.val = 1 then ⟨uUnit, 1, 1⟩ else ⟨1, 1, 1⟩⟩
  let key : SuzukiMST3Key K s (fun _ : Fin n ↦ 2) (fun _ : Fin n ↦ 2) :=
    { hr1 := fun _ ↦ by decide
      hr2 := fun _ ↦ by decide
      b1 := b
      b1_bijective := hb
      b2 := b
      b2_bijective := hb
      alpha1 := alpha1
      alpha1_b_ne_zero := fun i _ ↦ by dsimp only [alpha1]; split_ifs <;> exact one_ne_zero
      alpha1_c_ne_zero := fun i _ ↦ by dsimp only [alpha1]; split_ifs <;> exact one_ne_zero
      alpha2 := alpha2
      alpha2_b_ne_zero := fun i _ ↦ by dsimp only [alpha2]; split_ifs <;> exact one_ne_zero
      alpha2_c_ne_zero := fun i _ ↦ by dsimp only [alpha2]; split_ifs <;> exact one_ne_zero
      t1 := fun _ ↦ ⟨uUnit, 1, 1⟩
      t1_b_ne_zero := fun _ ↦ one_ne_zero
      t2 := fun _ ↦ ⟨uUnit, 1, 1⟩
      t2_b_ne_zero := fun _ ↦ one_ne_zero
      t_glue := rfl }
  refine ⟨key, fun R1 R2 m ↦ ?_⟩
  -- Part 1: compute ∏ a_i = u^2 and ∑ a_i = 1 for alpha1.
  have hstep14 : (key.step14DStar (key.encrypt R1 R2 m)).b ≠ key.beta1Sum R1 := by
    have hiff := key.step14DStar_b_eq_iff R1 R2 m
    dsimp only at hiff
    rw [ne_eq, hiff]
    let i0 : Fin n := ⟨0, h0_lt⟩
    let i1 : Fin n := ⟨1, h1_lt⟩
    have hi01 : i0 ≠ i1 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [i0, i1] at hv
      omega
    have hfun_a :
        (fun i : Fin n ↦ ((key.alpha1.entry i ((mixedRadixEquiv key.hr1).symm R1 i)).a : K)) =
          fun i : Fin n ↦ if i = i0 ∨ i = i1 then u else 1 := by
      funext i
      dsimp only [key, alpha1]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        apply h2
        rcases h1 with h0 | h1'
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1')
      · exfalso
        rcases h2 with rfl | rfl <;> simp [i0, i1] at h1
      · rfl
    have hprod :
        (∏ i : Fin n, ((key.alpha1.entry i ((mixedRadixEquiv key.hr1).symm R1 i)).a : K)) =
          u ^ 2 := by
      rw [hfun_a, Finset.prod_ite, Finset.prod_const_one, mul_one]
      have hfilter : Finset.univ.filter (fun i : Fin n ↦ i = i0 ∨ i = i1) = {i0, i1} := by
        ext i
        simp
      rw [hfilter, Finset.prod_pair hi01, sq]
    have hsum :
        (∑ i : Fin n, ((key.alpha1.entry i ((mixedRadixEquiv key.hr1).symm R1 i)).a : K)) =
          (1 : K) := by
      rw [hfun_a, Finset.sum_ite]
      have hfilter : Finset.univ.filter (fun i : Fin n ↦ i = i0 ∨ i = i1) = {i0, i1} := by
        ext i
        simp
      have hcompl_set :
          Finset.univ.filter (fun i : Fin n ↦ ¬(i = i0 ∨ i = i1)) =
            (Finset.univ : Finset (Fin n)) \ {i0, i1} := by
        ext i
        simp
      have hcompl :
          (Finset.univ.filter (fun i : Fin n ↦ ¬(i = i0 ∨ i = i1))).card = 2 * s - 1 := by
        rw [hcompl_set, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, Finset.card_pair hi01]
        dsimp only [n]
        omega
      rw [hfilter, Finset.sum_pair hi01, CharTwo.add_self_eq_zero, zero_add,
        Finset.sum_const, hcompl, nsmul_eq_mul, mul_one]
      have hodd : (2 * s - 1 : ℕ) = 2 * (s - 1) + 1 := by omega
      rw [hodd]
      push_cast
      rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    rw [hprod, hsum]
    intro hsq
    have hzero : (u + 1) ^ 2 = 0 := by
      have hexp : (u + 1) ^ 2 = u ^ 2 + 1 := by
        rw [add_pow_char, one_pow]
      rw [hexp, hsq, CharTwo.add_self_eq_zero]
    have hu_add : u + 1 = 0 := eq_zero_of_pow_eq_zero hzero
    have heq : u = 1 := by
      have := congrArg (fun x : K ↦ x + 1) hu_add
      simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
    exact hu1 heq
  -- Part 2: compute (alpha2'(R2)).b = u and ∑ b_i = 1 for alpha2.
  have hstep17 : key.step17D2Star (key.encrypt R1 R2 m) R1 ≠ ⟨1, 0, key.beta2Sum R2⟩ := by
    rw [key.step17D2Star_eq R1 R2 m]
    intro heq
    have hc := congrArg SuzukiDecomp.c heq
    have hcancel :
        (key.alpha2.eval key.hr2 R2).b +
            (∑ i : Fin n, (key.alpha2.entry i ((mixedRadixEquiv key.hr2).symm R2 i)).b) =
          0 := add_right_cancel (by simpa only [zero_add] using hc)
    have hsum_b :
        (∑ i : Fin n, (key.alpha2.entry i ((mixedRadixEquiv key.hr2).symm R2 i)).b) = (1 : K) := by
      have hfun :
          (fun i : Fin n ↦ (key.alpha2.entry i ((mixedRadixEquiv key.hr2).symm R2 i)).b) =
            fun _ ↦ (1 : K) := by
        funext i
        dsimp only [key, alpha2]
        split_ifs <;> rfl
      rw [hfun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      dsimp only [n]
      push_cast
      rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    have heval_b : (key.alpha2.eval key.hr2 R2).b = u := by
      -- List.finRange (2*s+1) starts with 0, 1, followed by 2*s-1 copies of ⟨1, 1, 1⟩.
      have hlist :
          ((List.finRange n).map fun i ↦
              key.alpha2.entry i ((mixedRadixEquiv key.hr2).symm R2 i)) =
            (⟨1, 1, 1⟩ : SuzukiDecomp K s) ::
              (⟨uUnit, 1, 1⟩ : SuzukiDecomp K s) ::
              List.replicate (2 * s - 1) (⟨1, 1, 1⟩ : SuzukiDecomp K s) := by
        apply List.ext_getElem
        · simp [n]; omega
        · intro idx hidx1 hidx2
          simp only [List.getElem_map, List.getElem_finRange]
          rcases idx with _ | idx1
          · simp [key, alpha2]
          · rcases idx1 with _ | idx2
            · simp [key, alpha2]
            · simp [key, alpha2]
      have hrep_a :
          ∀ g ∈ List.replicate (2 * s - 1) (⟨1, 1, 1⟩ : SuzukiDecomp K s), g.a = 1 := by
        intro g hg
        rw [List.mem_replicate] at hg
        rw [hg.2]
      have hrep_prod_a :
          (List.replicate (2 * s - 1) (⟨1, 1, 1⟩ : SuzukiDecomp K s)).prod.a = 1 :=
        list_prod_suzukiTwo_a _ hrep_a
      have hrep_prod_b :
          (List.replicate (2 * s - 1) (⟨1, 1, 1⟩ : SuzukiDecomp K s)).prod.b = 1 := by
        rw [list_prod_suzukiTwo_b _ hrep_a, List.map_replicate, List.sum_replicate,
          nsmul_eq_mul, mul_one]
        have hodd : (2 * s - 1 : ℕ) = 2 * (s - 1) + 1 := by omega
        rw [hodd]
        push_cast
        rw [CharTwo.two_eq_zero, zero_mul, zero_add]
      rw [BlockArray.eval_eq_list_prod]
      rw [hlist, List.prod_cons, List.prod_cons, mul_b, mul_b, hrep_prod_a, hrep_prod_b,
        mul_a, hrep_prod_a, Units.val_mul, Units.val_one, mul_one, one_mul, Units.val_mk0,
        CharTwo.add_self_eq_zero, add_zero, mul_one]
    rw [heval_b, hsum_b] at hcancel
    have heq_u : u = 1 := by
      have := congrArg (fun x : K ↦ x + 1) hcancel
      simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
    exact hu1 heq_u
  refine ⟨hstep14, hstep17, ?_⟩
  intro hdec
  have hR1 : key.beta1Equiv.symm (key.step14DStar (key.encrypt R1 R2 m)).b = R1 :=
    congrArg Prod.fst hdec
  have hval := congrArg key.beta1Equiv hR1
  rw [Equiv.apply_symm_apply] at hval
  exact hstep14 hval

/-- Unconditional concrete refutation and joint non-vacuity witness on $\mathbb{F}_8$ ($s = 1$). -/
public theorem suzukiMST3_refutation_witness_F8 :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2)
      (key : SuzukiMST3Key K 1 (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 2)),
      Fintype.card K = suzukiQ 1 ∧
      ∀ (R1 : Fin (∏ _ : Fin 3, 2)) (R2 : Fin (∏ _ : Fin 3, 2)) (m : SuzukiDecomp K 1),
        (key.step14DStar (key.encrypt R1 R2 m)).b ≠ key.beta1Sum R1 ∧
        key.step17D2Star (key.encrypt R1 R2 m) R1 ≠ ⟨1, 0, key.beta2Sum R2⟩ ∧
        key.decrypt (key.encrypt R1 R2 m) ≠ (R1, R2, m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = suzukiQ 1 := by
    rw [← Nat.card_eq_fintype_card, suzukiQ_eq_pow]
    exact GaloisField.card 2 3 (by decide)
  have hchar : CharP (GaloisField 2 3) 2 := charP_two_of_card_eq_suzukiQ hcard
  obtain ⟨key, hkey⟩ :=
    refute_suzukiMST3_step14_and_step17 (K := GaloisField 2 3) (s := 1) le_rfl hcard
  exact ⟨GaloisField 2 3, inferInstance, inferInstance, hchar, key, hcard, hkey⟩

/-- Classical generic MST3 instantiated unconditionally on the nonabelian Suzuki $2$-subgroup
$U(q)$ (`suzukiTwoSubgroup K s`) for every $s \ge 1$ and $K = \mathbb{F}_q$ ($q = 2^{2s+1}$),
using the genuine homomorphism `suzukiTwoProj : U(q) →* Z(U(q))` with $Z(U(q)) \le \ker f$. -/
public theorem exists_mst3_on_suzukiTwoSubgroup {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    ∃ sys : MST3System (suzukiTwoSubgroup K s) (fun _ : Fin (2 * s + 1) ↦ 2),
      Subgroup.center (suzukiTwoSubgroup K s) ≤ sys.f.ker := by
  obtain ⟨b, hb⟩ := binaryAdditiveBlockArray (K := K) (s := s) hcard
  let n : ℕ := 2 * s + 1
  let hr : ∀ _ : Fin n, 0 < 2 := fun _ ↦ by decide
  let beta : BlockArray (suzukiTwoSubgroup K s) (fun _ : Fin n ↦ 2) :=
    ⟨fun i k ↦ ⟨⟨1, 0, b.entry i k⟩, (mem_suzukiTwoSubgroup_iff _).mpr rfl⟩⟩
  have hbeta_mem : ∀ i k, beta.entry i k ∈ Subgroup.center (suzukiTwoSubgroup K s) := by
    intro i k
    exact (mem_center_suzukiTwoSubgroup_iff hs hcard _).mpr rfl
  have hbeta_eval : ∀ x : Fin (∏ _ : Fin n, 2),
      beta.eval hr x =
        ⟨⟨1, 0, ∑ i : Fin n, b.entry i ((mixedRadixEquiv hr).symm x i)⟩,
          (mem_suzukiTwoSubgroup_iff _).mpr rfl⟩ := by
    intro x
    apply Subtype.ext
    let j := (mixedRadixEquiv hr).symm x
    have hcoe :
        ((beta.eval hr x : suzukiTwoSubgroup K s) : SuzukiDecomp K s) =
          (((List.finRange n).map fun i ↦ b.entry i (j i)).map
            (fun c : K ↦ (⟨1, 0, c⟩ : SuzukiDecomp K s))).prod := by
      rw [BlockArray.eval_eq_list_prod,
        show ((List.map (fun i ↦ beta.entry i (j i)) (List.finRange n)).prod : SuzukiDecomp K s) =
          (suzukiTwoSubgroup K s).subtype
            ((List.map (fun i ↦ beta.entry i (j i)) (List.finRange n)).prod) from rfl,
        map_list_prod, List.map_map, List.map_map]
      rfl
    rw [hcoe, list_prod_thirdCoord, list_finRange_map_sum]
  have hbeta_sig :
      beta.IsLogSignatureOn hr
        (Subgroup.center (suzukiTwoSubgroup K s) : Set (suzukiTwoSubgroup K s)) := by
    rw [BlockArray.isLogSignatureOn_iff]
    refine ⟨fun x _ ↦ ?_, ?_, ?_⟩
    · rw [SetLike.mem_coe, hbeta_eval]
      exact (mem_center_suzukiTwoSubgroup_iff hs hcard _).mpr rfl
    · intro x₁ _ x₂ _ heq
      rw [hbeta_eval, hbeta_eval] at heq
      have hc :
          (∑ i : Fin n, b.entry i ((mixedRadixEquiv hr).symm x₁ i)) =
            ∑ i : Fin n, b.entry i ((mixedRadixEquiv hr).symm x₂ i) :=
        congrArg (fun g : suzukiTwoSubgroup K s ↦ g.1.c) heq
      exact hb.1 hc
    · intro g hg
      rw [SetLike.mem_coe, mem_center_suzukiTwoSubgroup_iff hs hcard] at hg
      obtain ⟨x, hx⟩ := hb.2 g.1.c
      dsimp only at hx
      refine ⟨x, Set.mem_univ _, ?_⟩
      rw [hbeta_eval, hx]
      ext : 1
      exact SuzukiDecomp.ext ((mem_suzukiTwoSubgroup_iff g.1).mp g.2).symm hg.symm rfl
  let gOut : suzukiTwoSubgroup K s := ⟨⟨1, 1, 0⟩, (mem_suzukiTwoSubgroup_iff _).mpr rfl⟩
  have hgOut_not_center : gOut ∉ Subgroup.center (suzukiTwoSubgroup K s) := by
    rw [mem_center_suzukiTwoSubgroup_iff hs hcard]
    exact one_ne_zero
  let sys : MST3System (suzukiTwoSubgroup K s) (fun _ : Fin n ↦ 2) :=
    { hr := hr
      beta := beta
      beta_mem_center := hbeta_mem
      beta_isLogSig := hbeta_sig
      alpha := ⟨fun _ _ ↦ gOut⟩
      alpha_not_mem_center := fun _ _ ↦ hgOut_not_center
      t := fun _ ↦ gOut
      t_not_mem_center := fun _ ↦ hgOut_not_center
      f := suzukiTwoProj hs hcard }
  refine ⟨sys, ?_⟩
  rw [(suzukiTwoProj_surjective_and_ker hs hcard).2]

end RefutationAndWitnesses

section SecurityAnalysis

/-- Attacks 1 and 2 (`paper.md:186-190`): the joint randomness space $(R_1, R_2) \in \mathbb{Z}_q^2$
has cardinality $q^2$. -/
public theorem attack1_attack2_search_space (s : ℕ) :
    Fintype.card (Fin (suzukiQ s) × Fin (suzukiQ s)) = (suzukiQ s) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, sq]

/-- Attack 3 (`paper.md:192-193`): each individual session-key component $R_k \in \mathbb{Z}_q$
has cardinality $q$. -/
public theorem attack3_search_space (s : ℕ) :
    Fintype.card (Fin (suzukiQ s)) = suzukiQ s :=
  Fintype.card_fin (suzukiQ s)

/-- Attack 4 (`paper.md:195-196`): a single masking element $t_{i(k)} \in A(P_\infty)$ lies in a
group of exact order $q^2(q - 1) < q^3$. -/
public theorem attack4_single_element_space {K : Type*} [Field K] [Fintype K] {s : ℕ}
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Nat.card (SuzukiDecomp K s) = (suzukiQ s) ^ 2 * (suzukiQ s - 1) ∧
      Nat.card (SuzukiDecomp K s) < (suzukiQ s) ^ 3 := by
  rw [natCard_suzukiDecomp, hcard]
  have hq : 8 ≤ suzukiQ s := suzukiQ_ge_eight hs
  refine ⟨rfl, ?_⟩
  have hsub : suzukiQ s - 1 < suzukiQ s := by omega
  calc
    (suzukiQ s) ^ 2 * (suzukiQ s - 1) < (suzukiQ s) ^ 2 * suzukiQ s :=
      Nat.mul_lt_mul_of_pos_left hsub (by positivity)
    _ = (suzukiQ s) ^ 3 := by ring

end SecurityAnalysis

end Papers.arxiv_2504_07318

end
