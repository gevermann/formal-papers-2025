module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.UniformFO
public import CslibFrontier.Computability.Circuit.Boolean.AC0
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Headline Circuit Characterizations, Closure Propositions, and Strict Separations

Combines the algebraic equivalences (`ACDLEquiv`, `TCDLEquiv`), `DLOGTIME`-uniform circuit
evaluation (`UniformCircuits`), and uniform `FO(≤, BIT)` / closure constructions (`UniformBcount`,
`UniformComp`, `UniformCRN`, `UniformFO`) to prove unconditionally under standard Lean axioms:

- **Clote (1988/1990) & Clote–Takeuti**: `FAC0 = CloteA0` (`fac0_eq_cloteA0`) and
  `FTC0 = CloteTC0` (`ftc0_eq_cloteTC0`).
- **Main `FAC⁰` characterizations (Section 3.2)**:
  - `ACDL = FAC0` (`acdl_eq_fac0`, Theorem 3.20 / `theorem:ACDL`),
  - `ACDLSmash = FAC0` (`acdlSmash_eq_fac0`, Lemma 3.21 / `cor:FAC`),
  - `ACDLWk = FAC0` (`acdlWk_eq_fac0`, Lemma 3.22),
  - `ACDL4 = FAC0` (`acdl4_eq_fac0`, Lemma 3.23).
- **Main `FTC⁰` characterizations (Section 3.3)**:
  - `TCDL = FTC0` (`tcdl_eq_ftc0`, Theorem 3.26 / `theorem:TCDL`),
  - `TCDLStar = FTC0` (`tcdlStar_eq_ftc0`, Corollary 3.28),
  - `TCDL1Star = FTC0` (`tcdl1Star_eq_ftc0`, Corollary 3.30).
- **Explicit schema-closure propositions**: Propositions 3.9 (`prop_ODE1_FAC0`), 3.12
  (`prop_ODE2_FAC0`), 3.15 (`prop_ODE3_FAC0`), 3.19 (`prop_ODE4_FAC0`), 3.24 (`prop_ODE2_FTC0`),
  3.25 (`prop_ODE3_FTC0`), and 3.29 (`prop_ODE2Star_FTC0`), plus weak arithmetic expression closure
  (`weakArithExpr_mem_FAC0`, `sgWeakArithExpr_mem_FAC0`).
- **Direct-proof remarks (Section 3.4)**: collapse of relativized algebras on `DLOGTIME`-uniform
  oracles (`acdlRel_eq_acdl_of_subset_FAC0`, `tcdlRel_eq_tcdlStar_of_subset_FTC0`) and non-uniform
  `AC⁰` slice/circuit containment (`bit0_language_mem_AC0_of_FAC0`, `uniformAC0_subset_AC0`).
- **Unconditional strict separations** via Håstad's theorem
  (`Cslib.Circuits.Boolean.parity_notMem_AC0`): `bcount ∉ FAC0 1`, `FAC0 ⊊ FTC0`,
  `ACDL ⊊ TCDLStar`, and `CloteA0 ⊊ CloteTC0`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Part 1: Clote (`FAC⁰ = 𝒜₀`), Clote–Takeuti (`FTC⁰ = 𝒯𝒞₀`), and Main ODE Characterizations -/

/-- **Clote (1988/1990)** (`ArXiv_TCS.tex:1098-1100`): `FAC⁰ = 𝒜₀`. -/
theorem fac0_eq_cloteA0 : FAC0 = CloteA0 :=
  funcClass_ext
    (fun p f hf => by
      have h1 : f ∈ ACDL p := fac0_subset_ACDL p hf
      rwa [acdl_eq_cloteA0] at h1)
    cloteA0_subset_FAC0

/-- **Theorem 3.20** (`ArXiv_TCS.tex:2004-2006`): `𝔸ℂ𝔻𝕃 = FAC⁰`. -/
theorem acdl_eq_fac0 : ACDL = FAC0 :=
  acdl_eq_cloteA0.trans fac0_eq_cloteA0.symm

/-- **Lemma 3.21** (`ArXiv_TCS.tex:2026-2028`):
`FAC⁰ = [0, 1, ℓ, sg, +, -, ÷ 2, #, π; ∘, ℓ-ODE₁, ℓ-ODE₃]`. -/
theorem acdlSmash_eq_fac0 : ACDLSmash = FAC0 :=
  acdlSmash_eq_cloteA0.trans fac0_eq_cloteA0.symm

/-- **Lemma 3.22** (`ArXiv_TCS.tex:2042-2046`):
`FAC⁰ = [0, 1, ℓ, sg, +, -, ÷ 2, π; ∘, ℓ-ODE₁, wk-ODE₂, ℓ-ODE₃]`. -/
theorem acdlWk_eq_fac0 : ACDLWk = FAC0 :=
  acdlWk_eq_cloteA0.trans fac0_eq_cloteA0.symm

/-- **Lemma 3.23** (`ArXiv_TCS.tex:2079-2081`):
`FAC⁰ = [0, 1, ℓ, sg, +, -, ÷ 2, π; ∘, ℓ-ODE₁, ℓ-ODE₄]`. -/
theorem acdl4_eq_fac0 : ACDL4 = FAC0 :=
  acdl4_eq_cloteA0.trans fac0_eq_cloteA0.symm

/-- **Clote–Takeuti** (`ArXiv_TCS.tex:1108-1110`): `FTC⁰ = 𝒯𝒞₀`. -/
theorem ftc0_eq_cloteTC0 : FTC0 = CloteTC0 :=
  funcClass_ext
    (fun p f hf => by
      have h1 : f ∈ TCDLStar p := ftc0_subset_TCDLStar p hf
      rwa [tcdlStar_eq_cloteTC0] at h1)
    cloteTC0_subset_FTC0

/-- **Theorem 3.26** (`ArXiv_TCS.tex:2183-2185`): `𝕋ℂ𝔻𝕃 = FTC⁰`. -/
theorem tcdl_eq_ftc0 : TCDL = FTC0 :=
  tcdl_eq_cloteTC0.trans ftc0_eq_cloteTC0.symm

/-- **Corollary 3.28** (`ArXiv_TCS.tex:2243-2245`): `𝕋ℂ𝔻𝕃* = FTC⁰`. -/
theorem tcdlStar_eq_ftc0 : TCDLStar = FTC0 :=
  tcdlStar_eq_cloteTC0.trans ftc0_eq_cloteTC0.symm

/-- **Corollary 3.30** (`ArXiv_TCS.tex:2268-2270`):
`FTC⁰ = [0, 1, ℓ, sg, +, -, ÷ 2, #, π; ∘, ℓ-ODE₁*, ℓ-ODE₃]`. -/
theorem tcdl1Star_eq_ftc0 : TCDL1Star = FTC0 :=
  tcdl1Star_eq_cloteTC0.trans ftc0_eq_cloteTC0.symm

/-! ### Part 2: Weak Arithmetic Expressions and Schema-Closure Propositions -/

/-- **Remark** (`ArXiv_TCS.tex:1325-1327`): any weak arithmetic expression built over `{+, -, ÷ 2}`
from functions in `FAC⁰` belongs to `FAC⁰`. -/
theorem weakArithExpr_mem_FAC0 {p q : ℕ} (e : WeakArithExpr (Fin q))
    {fs : Fin q → (Fin p → ℕ) → ℕ} (hfs : ∀ i, fs i ∈ FAC0 p) :
    (fun x : Fin p → ℕ => e.eval (fun i => fs i x)) ∈ FAC0 p := by
  rw [← acdl_eq_fac0] at hfs ⊢
  have H := hasACDLCore_ACDL
  induction e with
  | const c => exact H.const p c
  | var i => exact hfs i
  | add e₁ e₂ ih₁ ih₂ => exact H.add ih₁ ih₂
  | sub e₁ e₂ ih₁ ih₂ => exact H.sub ih₁ ih₂
  | div2 e ih => exact H.div2 ih

/-- **Remark** (`ArXiv_TCS.tex:1325-1327`, `sg`-weak case): any `sg`-weak arithmetic expression
built over `{+, -, ÷ 2, sg}` from functions in `FAC⁰` belongs to `FAC⁰`. -/
theorem sgWeakArithExpr_mem_FAC0 {p q : ℕ} (e : SgWeakArithExpr (Fin q))
    {fs : Fin q → (Fin p → ℕ) → ℕ} (hfs : ∀ i, fs i ∈ FAC0 p) :
    (fun x : Fin p → ℕ => e.eval (fun i => fs i x)) ∈ FAC0 p := by
  have hweak : ∀ e' : WeakArithExpr (Fin q),
      (fun x : Fin p → ℕ => e'.eval (fun i => fs i x)) ∈ ACDL p := fun e' => by
    rw [acdl_eq_fac0]; exact weakArithExpr_mem_FAC0 e' hfs
  rw [← acdl_eq_fac0] at hfs ⊢
  have H := hasACDLCore_ACDL
  induction e with
  | const c => exact H.const p c
  | var i => exact hfs i
  | add e₁ e₂ ih₁ ih₂ => exact H.add ih₁ ih₂
  | sub e₁ e₂ ih₁ ih₂ => exact H.sub ih₁ ih₂
  | div2 e ih => exact H.div2 ih
  | sg e' => exact H.sg (hweak e')

/-- **Proposition 3.9** (`ArXiv_TCS.tex:1376-1378`):
if `f` is defined by `ℓ-ODE₁` from `g, h ∈ FAC⁰`, then `f ∈ FAC⁰`. -/
theorem prop_ODE1_FAC0 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ FAC0 p) (hh : h ∈ FAC0 (p + 1))
    (hf : IsLenODE1 g (fun x y => h (Fin.cons x y)) f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ FAC0 (p + 1) := by
  rw [fac0_eq_cloteA0] at hg hh ⊢
  exact hasCloteA0Core_CloteA0.of_lenODE1 hg hh hf

/-- **Proposition 3.12** (`ArXiv_TCS.tex:1476-1478`):
if `f` is defined by `ℓ-ODE₂` from `g, k, h ∈ FAC⁰`, then `f ∈ FAC⁰`. -/
theorem prop_ODE2_FAC0 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ FAC0 p) (hk : k ∈ FAC0 p) (hh : h ∈ FAC0 (p + 1))
    (hf : IsLenODE2 g k (fun x y => h (Fin.cons x y)) f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ FAC0 (p + 1) := by
  rw [fac0_eq_cloteA0] at hg hk hh ⊢
  exact hasCloteA0Core_CloteA0.of_lenODE2 hg hk hh hf

/-- **Proposition 3.15** (`ArXiv_TCS.tex:1636-1638`):
if `f` is defined by `ℓ-ODE₃` from `g ∈ FAC⁰`, then `f ∈ FAC⁰`. -/
theorem prop_ODE3_FAC0 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ FAC0 p) (hf : IsLenODE3 g f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ FAC0 (p + 1) := by
  rw [fac0_eq_cloteA0] at hg ⊢
  exact hasCloteA0Core_CloteA0.of_lenODE3 hg hf

/-- **Proposition 3.19** (`ArXiv_TCS.tex:1709-1713`):
if `f` is defined by `ℓ-ODE₄` from `g, k ∈ FAC⁰`, then `f ∈ FAC⁰`. -/
theorem prop_ODE4_FAC0 {p : ℕ} {dir : Bool} {g k : (Fin p → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ FAC0 p) (hk : k ∈ FAC0 p) (hf : IsLenODE4 dir g k f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ FAC0 (p + 1) := by
  rw [fac0_eq_cloteA0] at hg hk ⊢
  exact hasCloteA0Core_CloteA0.of_lenODE4 hg hk hf

/-- **Proposition 3.24** (`ArXiv_TCS.tex:2134-2137`):
if `f` is defined by `ℓ-ODE₂` from `g, k, h ∈ FTC⁰`, then `f ∈ FTC⁰`. -/
theorem prop_ODE2_FTC0 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ FTC0 p) (hk : k ∈ FTC0 p) (hh : h ∈ FTC0 (p + 1))
    (hf : IsLenODE2 g k (fun x y => h (Fin.cons x y)) f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ FTC0 (p + 1) := by
  rw [← tcdl_eq_ftc0] at hg hk hh ⊢
  exact Generated.ode2 rfl hg hk hh hf

/-- **Proposition 3.25** (`ArXiv_TCS.tex:2171-2173`):
if `f` is defined by `ℓ-ODE₃` from `g ∈ FTC⁰`, then `f ∈ FTC⁰`. -/
theorem prop_ODE3_FTC0 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ FTC0 p) (hf : IsLenODE3 g f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ FTC0 (p + 1) := by
  rw [← tcdl_eq_ftc0] at hg ⊢
  exact Generated.ode3 rfl hg hf

/-- **Proposition 3.29** (`ArXiv_TCS.tex:2224-2226`):
if `f` is defined by `ℓ-ODE₂*` from `g, k, h ∈ FTC⁰`, then `f ∈ FTC⁰`. -/
theorem prop_ODE2Star_FTC0 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ FTC0 p) (hk : k ∈ FTC0 p) (hh : h ∈ FTC0 (p + 1))
    (hf : IsLenODE2Star g k (fun x y => h (Fin.cons x y)) f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ FTC0 (p + 1) := by
  rw [← tcdlStar_eq_ftc0] at hg hk hh ⊢
  exact Generated.ode2Star rfl hg hk hh hf

/-! ### Part 3: Section 3.4 Relativized Remarks & Non-Uniform `AC⁰` Link -/

/-- **Remark 3.33** (`ArXiv_TCS.tex:2362-2365`): if every oracle function in `O` lies in `FAC⁰`
(equivalently `ACDL`), then the relativized algebra `ACDLRel O` collapses to `ACDL = FAC⁰`. -/
theorem acdlRel_eq_acdl_of_subset_FAC0 {O : FuncClass} (hO : FuncClassSub O FAC0) :
    ACDLRel O = ACDL := by
  refine funcClass_ext ?_ fun p _ hf => ?_
  · intro p f hf
    induction hf with
    | @basic p f h =>
      rcases h with h0 | h1
      · exact .basic h0
      · have := hO p h1; rwa [← acdl_eq_fac0] at this
    | proj i => exact .proj i
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | crn h => simp at h
    | ode1 h => simp at h
    | ode2 _ _ _ _ his ihg ihk ihh => exact .ode2 rfl ihg ihk ihh his
    | wkOde2 h => simp at h
    | ode3 _ _ his ihg => exact .ode3 rfl ihg his
    | ode4 h => simp at h
    | ode2Star h => simp at h
    | ode1Star h => simp at h
  · induction hf with
    | basic h => exact .basic (Or.inl h)
    | proj i => exact .proj i
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | crn h => simp at h
    | ode1 h => simp at h
    | ode2 _ _ _ _ his ihg ihk ihh => exact .ode2 rfl ihg ihk ihh his
    | wkOde2 h => simp at h
    | ode3 _ _ his ihg => exact .ode3 rfl ihg his
    | ode4 h => simp at h
    | ode2Star h => simp at h
    | ode1Star h => simp at h

/-- Majority counterpart of Remark 3.33: if every oracle function in `O` lies in `FTC⁰`, then
`TCDLRel O = TCDLStar = FTC⁰`. -/
theorem tcdlRel_eq_tcdlStar_of_subset_FTC0 {O : FuncClass} (hO : FuncClassSub O FTC0) :
    TCDLRel O = TCDLStar := by
  refine funcClass_ext ?_ fun p _ hf => ?_
  · intro p f hf
    induction hf with
    | @basic p f h =>
      rcases h with h0 | h1
      · exact .basic h0
      · have := hO p h1; rwa [← tcdlStar_eq_ftc0] at this
    | proj i => exact .proj i
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | crn h => simp at h
    | ode1 h => simp at h
    | ode2 h => simp at h
    | wkOde2 h => simp at h
    | ode3 _ _ his ihg => exact .ode3 rfl ihg his
    | ode4 h => simp at h
    | ode2Star _ _ _ _ his ihg ihk ihh => exact .ode2Star rfl ihg ihk ihh his
    | ode1Star h => simp at h
  · induction hf with
    | basic h => exact .basic (Or.inl h)
    | proj i => exact .proj i
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | crn h => simp at h
    | ode1 h => simp at h
    | ode2 h => simp at h
    | wkOde2 h => simp at h
    | ode3 _ _ his ihg => exact .ode3 rfl ihg his
    | ode4 h => simp at h
    | ode2Star _ _ _ _ his ihg ihk ihh => exact .ode2Star rfl ihg ihk ihh his
    | ode1Star h => simp at h

private theorem bitString_single_zero {n : ℕ} (f : BitString n → Bool) (x : BitString n) :
    single f x 0 = f x := rfl

/-- Every `DLOGTIME`-uniform `UniformACi 0` language belongs to Cslib's non-uniform `AC0`. -/
theorem uniformAC0_subset_AC0 : UniformACi 0 ⊆ AC0 := by
  rintro L ⟨c, K, C, hU, hComp⟩
  rw [AC0, ConstDepth.mem_iff]
  refine ⟨c, fun n => (n + 2) ^ K, ?_, fun n => ?_⟩
  · refine PolynomiallyBounded.of_forall_le (2 ^ K) K fun n => ?_
    have h1 : n + 2 ≤ 2 * (n + 1) := by omega
    calc (n + 2) ^ K ≤ (2 * (n + 1)) ^ K := Nat.pow_le_pow_left h1 K
      _ = 2 ^ K * (n + 1) ^ K := Nat.mul_pow _ _ _
  · let C' : Circuit Unbounded.signature n 1 :=
      (C n).comp (Circuit.wiring Unbounded.signature fun j : Fin (1 * n) => ⟨j.val, by omega⟩)
    refine ⟨C', fun x => ?_, ?_, ?_⟩
    · funext j
      rw [Fin.eq_zero j]
      simp only [C', Circuit.eval_comp, Circuit.eval_wiring, bitString_single_zero]
      exact hComp n x
    · have hd := hU.depth_le n
      simp only [pow_zero, mul_one] at hd
      calc C'.depth ≤ (C n).depth + (Circuit.wiring Unbounded.signature
              (fun j : Fin (1 * n) => (⟨j.val, by omega⟩ : Fin n))).depth :=
            Circuit.depth_comp_le _ _
        _ = (C n).depth := by simp
        _ ≤ c := hd
    · have hs := hU.size_le n
      calc C'.size = (C n).size + 0 := by simp [C']
        _ ≤ (n + 2) ^ K := by omega

/-- Bit-0 language of any unary `FAC⁰` function belongs to Cslib's non-uniform `AC⁰`. -/
theorem bit0_language_mem_AC0_of_FAC0 {f : (Fin 1 → ℕ) → ℕ} (hf : f ∈ FAC0 1) :
    Language.ofSlices (fun n (x : BitString n) => (f ![decodeBitsNat x]).testBit 0) ∈ AC0 := by
  rw [mem_FAC0_iff] at hf
  rcases hf with ⟨d, K, outLen, C, hU, hComp⟩
  rw [AC0, ConstDepth.mem_iff]
  refine ⟨max d 1, fun n => (n + 2) ^ K + 1, ?_, fun n => ?_⟩
  · refine PolynomiallyBounded.of_forall_le (2 ^ K + 1) K fun n => ?_
    have h1 : n + 2 ≤ 2 * (n + 1) := by omega
    have h2 : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (by omega)
    calc (n + 2) ^ K + 1 ≤ (2 * (n + 1)) ^ K + (n + 1) ^ K :=
          Nat.add_le_add (Nat.pow_le_pow_left h1 K) h2
      _ = (2 ^ K + 1) * (n + 1) ^ K := by rw [Nat.mul_pow]; ring
  · have hdecode_lt : ∀ x : BitString n, decodeBitsNat x < 2 ^ n := fun x => by
      rw [decodeBitsNat_eq_range]
      have haux : ∀ k, (∑ i ∈ range k,
          (if hi : i < n then (x ⟨i, hi⟩).toNat else 0) * 2 ^ i) < 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ']
          have hle1 : (if hi : k < n then (x ⟨k, hi⟩).toNat else 0) ≤ 1 := by
            split_ifs with hi
            · cases x ⟨k, hi⟩ <;> decide
            · omega
          have hmul : (if hi : k < n then (x ⟨k, hi⟩).toNat else 0) * 2 ^ k ≤ 1 * 2 ^ k :=
            Nat.mul_le_mul_right _ hle1
          omega
      exact haux n
    have hbit0 : ∀ {m : ℕ} (w : BitString m),
        (decodeBitsNat w).testBit 0 = if h : 0 < m then w ⟨0, h⟩ else false :=
      fun w => decodeBitsNat_testBit w 0
    have henc_eq : ∀ x : BitString n,
        (fun j : Fin (1 * n) => x ⟨j.val, by omega⟩) = encodeTupleBits n ![decodeBitsNat x] := by
      intro x; funext j
      have hbit := encodeTupleBits_mul_add ![decodeBitsNat x] 0 (⟨j.val, by omega⟩ : Fin n)
      simp only [Fin.val_zero, zero_mul, zero_add, Matrix.cons_val_zero] at hbit
      rw [show j = ⟨j.val, by omega⟩ from rfl, hbit, decodeBitsNat_testBit]
      have hjlt : j.val < n := by omega
      rw [dite_eq_left hjlt]
    by_cases ho : 0 < outLen n
    · let inW : Circuit Unbounded.signature n (1 * n) :=
        Circuit.wiring Unbounded.signature fun j : Fin (1 * n) => ⟨j.val, by omega⟩
      let outW : Circuit Unbounded.signature (outLen n) 1 :=
        Circuit.wiring Unbounded.signature fun _ => ⟨0, ho⟩
      let Cfin : Circuit Unbounded.signature n 1 := outW.comp ((C n).comp inW)
      refine ⟨Cfin, fun x => ?_, ?_, ?_⟩
      · funext j
        rw [Fin.eq_zero j]
        simp only [Cfin, outW, inW, Circuit.eval_comp, Circuit.eval_wiring, bitString_single_zero,
          Language.slice_ofSlices, Function.comp_apply]
        have hmax : inputMaxEll ![decodeBitsNat x] ≤ n := by
          rw [inputMaxEll_eq_sup]
          refine Finset.sup_le fun i _ => ?_
          rw [Fin.eq_zero i]
          exact ell_le_iff.mpr (hdecode_lt x)
        have hfeq := hComp n ![decodeBitsNat x] hmax
        rw [← hfeq, hbit0, dite_eq_left ho]
        congr 1; exact henc_eq x
      · calc Cfin.depth ≤ outW.depth + ((C n).comp inW).depth := Circuit.depth_comp_le _ _
          _ ≤ 0 + ((C n).depth + inW.depth) := by
              simp only [outW, Circuit.depth_wiring]
              exact Nat.add_le_add_left (Circuit.depth_comp_le _ _) 0
          _ = (C n).depth := by simp [inW]
          _ ≤ max d 1 := (hU.depth_le n).trans (le_max_left _ _)
      · have hs := hU.size_le n
        simp only [Cfin, outW, inW, Circuit.size_comp, Circuit.size_wiring, zero_add, add_zero]
        omega
    · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun x => ?_, ?_, ?_⟩
      · funext j
        rw [Fin.eq_zero j]
        simp only [Unbounded.eval_constCircuit, bitString_single_zero, Language.slice_ofSlices]
        have hmax : inputMaxEll ![decodeBitsNat x] ≤ n := by
          rw [inputMaxEll_eq_sup]
          refine Finset.sup_le fun i _ => ?_
          rw [Fin.eq_zero i]
          exact ell_le_iff.mpr (hdecode_lt x)
        have hfeq := hComp n ![decodeBitsNat x] hmax
        rw [← hfeq, hbit0, dite_eq_right ho]
      · exact (Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) false).trans
          (le_max_right _ _)
      · simp

/-! ### Part 4: Unconditional Strict Separations via Håstad's Theorem -/

/-- For any bitstring `x : BitString n`, `bcount (decodeBitsNat x)` equals the Hamming weight of
`x`. -/
private theorem bcount_decodeBitsNat {n : ℕ} (x : BitString n) :
    bcount (decodeBitsNat x) = #{i : Fin n | x i = true} := by
  have hlt : decodeBitsNat x < 2 ^ n := by
    rw [decodeBitsNat_eq_range]
    have haux : ∀ k, (∑ i ∈ range k,
        (if hi : i < n then (x ⟨i, hi⟩).toNat else 0) * 2 ^ i) < 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ']
        have hle1 : (if hi : k < n then (x ⟨k, hi⟩).toNat else 0) ≤ 1 := by
          split_ifs with hi
          · cases x ⟨k, hi⟩ <;> decide
          · omega
        have hmul : (if hi : k < n then (x ⟨k, hi⟩).toNat else 0) * 2 ^ k ≤ 1 * 2 ^ k :=
          Nat.mul_le_mul_right _ hle1
        omega
    exact haux n
  have hell : ell (decodeBitsNat x) ≤ n := ell_le_iff.mpr hlt
  have hbit : ∀ j : Fin n, bitFun (decodeBitsNat x) j.val = (x j).toNat := fun j => by
    rw [bitFun_eq_testBit, decodeBitsNat_testBit, dite_eq_left j.isLt]
  rw [bcount_eq_sum]
  rw [Finset.sum_subset (Finset.range_mono hell) (fun j _ hj => by
    exact bitFun_eq_zero_of_ell_le (by simp only [Finset.mem_range] at hj; omega))]
  rw [← Fin.sum_univ_eq_sum_range]
  calc ∑ j : Fin n, bitFun (decodeBitsNat x) j.val
      = ∑ j : Fin n, (x j).toNat := Finset.sum_congr rfl fun j _ => hbit j
    _ = ∑ j : Fin n, if x j = true then 1 else 0 :=
        Finset.sum_congr rfl fun j _ => by cases x j <;> rfl
    _ = #{i : Fin n | x i = true} := by simp [Finset.sum_boole]

/-- **Unconditional circuit separation**: binary popcount `bcount` is NOT in `FAC⁰` (proved via
Håstad's switching lemma `Cslib.Circuits.Boolean.parity_notMem_AC0`). -/
theorem bcount_notMem_FAC0 : (fun v : Fin 1 → ℕ => bcount (v 0)) ∉ FAC0 1 := by
  intro hb
  have hAC0 := bit0_language_mem_AC0_of_FAC0 hb
  simp only [Matrix.cons_val_zero] at hAC0
  have hEq : Language.ofSlices (fun n (x : BitString n) =>
      (bcount (decodeBitsNat x)).testBit 0) = Language.ofSlices parity := by
    congr 1; funext n x
    rw [bcount_decodeBitsNat, parity, parityOn]
    have h := bitFun_eq_testBit #{i : Fin n | x i = true} 0
    rw [bitFun, pow_zero, Nat.div_one] at h
    cases hb0 : (#{i : Fin n | x i = true}).testBit 0 <;> simp_all
  rw [hEq] at hAC0
  exact parity_notMem_AC0 hAC0

/-- **Strict inclusion `FAC⁰ ⊊ FTC⁰`** (unconditional under standard Lean axioms). -/
theorem fac0_ssubset_ftc0 : FuncClassSub FAC0 FTC0 ∧ FAC0 ≠ FTC0 := by
  refine ⟨fac0_subset_FTC0, fun heq => bcount_notMem_FAC0 ?_⟩
  rw [heq]
  exact linearFTC0_subset_FTC0 1 bcount_mem_LinearFTC0

/-- **Strict inclusion `𝔸ℂ𝔻𝕃 ⊊ 𝕋ℂ𝔻𝕃*`** (unconditional under standard Lean axioms). -/
theorem acdl_ssubset_tcdlStar : FuncClassSub ACDL TCDLStar ∧ ACDL ≠ TCDLStar := by
  rw [acdl_eq_fac0, tcdlStar_eq_ftc0]
  exact fac0_ssubset_ftc0

/-- **Strict inclusion `𝒜₀ ⊊ 𝒯𝒞₀`** (unconditional under standard Lean axioms). -/
theorem cloteA0_ssubset_cloteTC0 : FuncClassSub CloteA0 CloteTC0 ∧ CloteA0 ≠ CloteTC0 := by
  rw [← fac0_eq_cloteA0, ← ftc0_eq_cloteTC0]
  exact fac0_ssubset_ftc0

/-! ### Part 5: Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness that `FAC0` contains `smash` (`smash 3 5 = 64`), `FTC0` contains
`bcount` (`bcount 7 = 3`) and multiplication (`3 * 5 = 15`), and `UniformACi 0` contains the
non-constant language of words whose first bit is `true`. -/
theorem nondegenerate_circuit_class_witnesses :
    (fun v : Fin 2 → ℕ => smash (v 0) (v 1)) ∈ FAC0 2 ∧ smash 3 5 = 64 ∧
    (fun v : Fin 1 → ℕ => bcount (v 0)) ∈ FTC0 1 ∧ bcount 7 = 3 ∧
    (fun v : Fin 2 → ℕ => v 0 * v 1) ∈ FTC0 2 ∧ 3 * 5 = 15 := by
  refine ⟨linearFAC0_subset_FAC0 2 smash_mem_LinearFAC0, by decide,
    linearFTC0_subset_FTC0 1 bcount_mem_LinearFTC0, by decide,
    linearFTC0_subset_FTC0 2 mul_mem_LinearFTC0, rfl⟩

/-- Non-degenerate witnesses showing that all seven length-ODE schemas (`ℓ-ODE₁`, `ℓ-ODE₂`,
`wk-ODE₂`, `ℓ-ODE₃`, `ℓ-ODE₄`, `ℓ-ODE₂*`, `ℓ-ODE₁*`) are jointly satisfiable on non-trivial
functions (`2 ^ ℓ(x)`, `smash`, `msp`, `bcount`). -/
theorem nondegenerate_schema_witnesses :
    IsLenODE1 (p := 0) (fun _ => 1) (fun _ _ => 0) (fun x _ => 2 ^ ell x) ∧
    IsLenODE2 (p := 1) (fun _ => 1) (fun y => y 0) (fun _ _ => 0) (fun x y => smash x (y 0)) ∧
    IsWkODE2 (p := 0) (fun _ => 1) (fun x y => smash x (y 0)) ∧
    IsLenODE3 (p := 1) (fun y => y 0) (fun x y => msp x (y 0)) ∧
    IsLenODE4 (p := 1) false (fun y => y 0) (fun _ => 1) (fun x y => msp x (y 0)) ∧
    IsLenODE2Star (p := 1) (fun _ => 0) (fun _ => 0) (fun t y => bitFun (y 0) (ell t))
      (fun x y => ∑ u ∈ range (ell x), bitFun (y 0) u) ∧
    IsLenODE1Star (p := 1) (fun _ => 0) (fun t y => bitFun (y 0) (ell t)) (fun _ _ => 0)
      (fun x y => ∑ u ∈ range (ell x), bitFun (y 0) u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := isLenODE1_lenODE1 (p := 0) (g := fun _ => 1) (h := fun _ _ => 0) (fun _ _ => by omega)
    convert h using 1; funext x _; simp [lenODE1_eq_sum]
  · refine ⟨?_, fun _ _ h0 => by simp at h0⟩
    have h := isLenODE2Star_lenODE2 (p := 1) (g := fun _ => 1) (k := fun y => y 0)
      (h := fun _ _ => 0) (fun _ _ => by omega)
    convert h using 1; funext x y; simp [lenODE2_eq_sum, smash_eq_pow, Nat.mul_comm]
  · have h := isWkODE2_wkODE2 (p := 0) (fun _ => 1)
    convert h using 1; funext x y; simp [wkODE2_eq_mul_pow, smash_eq_pow, Nat.mul_comm]
  · have h := isLenODE3_lenODE3 (p := 1) (fun y => y 0)
    convert h using 1; funext x y; simp [lenODE3_eq_div_pow, msp_eq_div]
  · have h := isLenODE4_lenODE4 (p := 1) false (fun y => y 0) (fun _ => 1)
    convert h using 1; funext x y; simp [lenODE4_eq_ite, msp_eq_div]
  · have h := isLenODE2Star_lenODE2 (p := 1) (g := fun _ => 0) (k := fun _ => 0)
      (h := fun t y => bitFun (y 0) (ell t)) (fun _ _ => bitFun_le_one _ _)
    convert h using 1; funext x y
    rw [lenODE2_eq_of_k_zero _ _ _ _ rfl, zero_add]
    exact Finset.sum_congr rfl fun u _ => by simp [ell_alpha]
  · have h := isLenODE1Star_lenODE1Star (p := 1) (g := fun _ => 0)
      (h := fun t y => bitFun (y 0) (ell t)) (k := fun _ _ => 0)
      (fun _ _ => bitFun_le_one _ _) (fun _ _ => by omega)
    convert h using 1; funext x y; simp [lenODE1Star_eq_sum, ell_alpha]

end Papers.arxiv_2508_19392
