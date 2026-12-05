module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown, Ricardo Suárez, "Algebraic
   structures arising from the finite condensation on linear orders", arXiv:2505.01936,
   https://arxiv.org/abs/2505.01936, DOI: https://doi.org/10.1007/s11083-026-09738-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01936.FiniteDegreeCNF

/-!
# Quasi-Linearity of the Finite Condensation Derivative on Finite-Degree CNFs

Formalizes CNF normalization arithmetic (`cnfAdd`, `cnfSMul`, `cnfRightMul`, `cnfListAdd`),
scalar-multiplication formulas, derivative scaling laws, exact distribution of `bsd` over
addition, finite sums of limit ordinals, linearity on limit ordinals of degree at least `2`,
general quasi-linearity on finite linear combinations, and right scalar invariance of `bsd`,
anchored to the remainder of §6 (L715–1002) in
`linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`).

## Main declarations

- Normalization ops: `cnfEvalFin_eq_lift`, `cnfAdd`, `cnfSMul`, `cnfRightMul`, `cnfListAdd`,
  `cnfEvalFin_cnfAdd`, `cnfEvalFin_cnfSMul`, `cnfEvalFin_cnfRightMul`, `cnfEvalFin_cnfListAdd`,
  `cnfAdd_apply`, `cnfDeg_cnfAdd`, `bsd_cnfAdd_eq`, `bsd_cnfSMul_eq`, `bsd_cnfRightMul_eq`,
  `bsd_cnfListAdd_eq`.
- Scalar multiplication & derivative: `lexMul_natCast_eq_of_hasFiniteDeg`,
  `cnfSMul_eq_cnfAdd_single`, `cnfSMul_apply`, `bsd_cnfSMul_eq_cnfAdd_single`,
  `bsd_cnfSMul_of_two_le_deg`, `condenseOrd_lexMul_natCast_of_two_le_deg`,
  `bsd_cnfSMul_of_deg_one`, `condenseOrd_lexMul_natCast_of_deg_one`,
  `bsd_cnfSMul_ne_cnfSMul_bsd_of_deg_one`, `bsd_cnfSMul_eq_cnfSMul_bsd_of_isLimitCNF`.
- Addition & finite limit sums: `bsd_cnfAdd_of_isPosLimitCNF_or_two_le_deg`,
  `bsd_cnfAdd_add_one_of_succ_of_deg_le_one`, `bsd_cnfAdd_eq_iff`,
  `condenseOrd_add_of_hasFiniteDeg`, `condenseOrd_add_eq_iff_of_hasFiniteDeg`,
  `bsd_cnfListAdd_of_isLimitCNF`, `bsd_cnfListAdd_ofFn_of_isLimitCNF`,
  `condenseOrd_list_sum_of_isSuccLimit`, `condenseOrd_sum_ofFn_of_isSuccLimit`.
- Linearity & quasi-linearity: `bsd_linear_of_isPosLimitCNF_of_two_le_deg`,
  `condenseOrd_linear_of_isSuccLimit_of_two_le_deg`, `bsd_linear_cnf_of_lt`,
  `bsd_linear_cnf_of_eq`, `bsd_linear_cnf_of_gt`, `condenseOrd_linear_of_lt`,
  `condenseOrd_linear_of_eq`, `condenseOrd_linear_of_gt`, `bsd_linear_comb_list_eq_one`,
  `bsd_linear_comb_list_eq_two`, `bsd_linear_comb_fin_eq_one`, `bsd_linear_comb_fin_eq_two`,
  `condenseOrd_linear_comb_fin_eq_one`, `condenseOrd_linear_comb_fin_eq_two`,
  `erratum_lol_literal_deg_coeff`, `bsd_omega0_sq_add_omega0_not_limit`.
- Right multiplication: `cnfRightMul_eq_update_zero`, `bsd_cnfRightMul`,
  `condenseOrd_lexMul_natCast_right`.

## Source correspondence (`arXiv:2505.01936v4`, §6)

- Remark (L717–719): `cnfAdd`, `cnfSMul`, `cnfRightMul`, `cnfListAdd`, `bsd_cnfAdd_eq`,
  `bsd_cnfSMul_eq`, `bsd_cnfRightMul_eq`, `bsd_cnfListAdd_eq`.
- `\label{scalar times alpha formula}` (L725–743): `lexMul_natCast_eq_of_hasFiniteDeg`,
  `cnfSMul_eq_cnfAdd_single`, `cnfSMul_apply`.
- `\label{scalar times derivative of alpha}` (L747–777): `bsd_cnfSMul_of_two_le_deg`,
  `condenseOrd_lexMul_natCast_of_two_le_deg`, `bsd_cnfSMul_of_deg_one`,
  `condenseOrd_lexMul_natCast_of_deg_one`, `bsd_cnfSMul_ne_cnfSMul_bsd_of_deg_one`.
- `\label{when bsd distributes over addition}` (L779–885):
  `bsd_cnfAdd_of_isPosLimitCNF_or_two_le_deg`, `bsd_cnfAdd_add_one_of_succ_of_deg_le_one`,
  `bsd_cnfAdd_eq_iff`, `condenseOrd_add_of_hasFiniteDeg`,
  `condenseOrd_add_eq_iff_of_hasFiniteDeg`.
- `\label{bsd distributes over finite sums of limits}` (L889–894):
  `bsd_cnfListAdd_of_isLimitCNF`, `bsd_cnfListAdd_ofFn_of_isLimitCNF`,
  `condenseOrd_list_sum_of_isSuccLimit`, `condenseOrd_sum_ofFn_of_isSuccLimit`.
- `\label{bsd is linear on limit ordinals of finite degree at least 2}` (L896–948):
  `bsd_linear_of_isPosLimitCNF_of_two_le_deg`, `condenseOrd_linear_of_isSuccLimit_of_two_le_deg`,
  `bsd_linear_cnf_of_lt`, `bsd_linear_cnf_of_eq`, `bsd_linear_cnf_of_gt`,
  `condenseOrd_linear_of_lt`, `condenseOrd_linear_of_eq`, `condenseOrd_linear_of_gt`.
- `\label{lol}` and L973 remark (L954–973): `bsd_linear_comb_list_eq_one`,
  `bsd_linear_comb_list_eq_two`, `bsd_linear_comb_fin_eq_one`, `bsd_linear_comb_fin_eq_two`,
  `condenseOrd_linear_comb_fin_eq_one`, `condenseOrd_linear_comb_fin_eq_two`,
  `erratum_lol_literal_deg_coeff`, `bsd_omega0_sq_add_omega0_not_limit`.
- `\label{right multiplication by scalars mod finite does nothing}` (L986–1002):
  `cnfRightMul_eq_update_zero`, `bsd_cnfRightMul`, `condenseOrd_lexMul_natCast_right`.

## Formalization Notes

- L718: writes `b^m + \cdots + b_0` for `b_m \omega^m + \cdots + b_0`.
- L732: writes `(p - a)a_0` for `(p - 1)a_0`.
- L756: writes "principal tail ... of `\alpha`" for
  "principal tail ... of `\bsd(\alpha)`".
- L772: writes `c_\alpha = 1` if `a_0 > 1`, omitting
  `a_0 = 1`; the sharp condition is `a_0 > 0`.
- L794: writes `\deg(\deg(\beta))` for
  `\deg(\bsd(\beta))`.
- L857: writes `\beta_1 > 0` for `b_1 > 0`.
- L957, L961, L968: writes `\omega^{\deg(a_i) - 1}` for
  `\omega^{\deg(\alpha_i) - 1}`; literally `\deg(a_i) = 0`, which fails whenever
  `\deg(\alpha_i) ≥ 2` (`erratum_lol_literal_deg_coeff`).
- L973: cites "Proposition `\ref{lol}`" instead of "Theorem `\ref{lol}`" (and notes non-closure of
  limit CNFs under `bsd` at `\omega^2 + \omega \mapsto \omega + 1`, formalized by
  `bsd_omega0_sq_add_omega0_not_limit`).
-/

public section

namespace Papers.arxiv_2505_01936

universe u

section CNFNormalizationOps

private lemma ite_true_of {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left_iff.mpr (fun hp ↦ absurd h hp)
private lemma ite_false_of {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)
private lemma lift_omega0_pow_nat (i : ℕ) :
    Ordinal.lift.{u, 0} ((Ordinal.omega0 : Ordinal.{0}) ^ i) =
      (Ordinal.omega0 : Ordinal.{u}) ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ, Ordinal.lift_mul, ih, Ordinal.lift_omega0]
private lemma lift_finDegSum (c : ℕ → ℕ) (n : ℕ) :
    Ordinal.lift.{u, 0} (finDegSum.{0} c n) = finDegSum.{u} c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finDegSum_succ, finDegSum_succ, Ordinal.lift_add, lexMul_def, Ordinal.lift_mul,
      lift_omega0_pow_nat, Ordinal.lift_natCast, ← lexMul_def, ih]
/-- Universe-lifting formula: `cnfEvalFin.{u} f = Ordinal.lift (cnfEvalFin.{0} f)`. -/
theorem cnfEvalFin_eq_lift (f : FiniteDegCNF) :
    cnfEvalFin.{u} f = Ordinal.lift.{u, 0} (cnfEvalFin.{0} f) := by
  rw [cnfEvalFin_eq_finDegSum_cnfDeg, cnfEvalFin_eq_finDegSum_cnfDeg, lift_finDegSum]
/-- Every natural number has finite degree (`< ω ^ ω`). -/
theorem hasFiniteDeg_natCast (p : ℕ) : HasFiniteDeg (p : Ordinal.{u}) :=
  hasFiniteDeg_of_le (Ordinal.natCast_lt_omega0 p).le (by simpa using hasFiniteDeg_omega0_pow 1)
/-- Finite list sums of finite-degree ordinals have finite degree. -/
theorem hasFiniteDeg_list_sum {l : List Ordinal.{u}} (hl : ∀ α ∈ l, HasFiniteDeg α) :
    HasFiniteDeg l.sum := by
  induction l with
  | nil => simpa using hasFiniteDeg_zero
  | cons a t ih =>
    rw [List.sum_cons]
    exact hasFiniteDeg_add (hl a List.mem_cons_self)
      (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))

private lemma cnfEvalFin_phi (α : FiniteDegOrd.{u}) : cnfEvalFin.{u} (phi α) = α.1 :=
  (phiInv_coe (phi α)).symm.trans (congrArg Subtype.val (phiInv_phi α))

/-- Normalized CNF addition: `Φ(Φ⁻¹ f + Φ⁻¹ g)`. -/
noncomputable def cnfAdd (f g : FiniteDegCNF) : FiniteDegCNF :=
  phi ⟨(phiInv.{0} f).1 + (phiInv.{0} g).1, hasFiniteDeg_add (phiInv.{0} f).2 (phiInv.{0} g).2⟩
/-- Definitional formula for `cnfAdd`. -/
theorem cnfAdd_def (f g : FiniteDegCNF) : cnfAdd f g =
    phi ⟨(phiInv.{0} f).1 + (phiInv.{0} g).1,
      hasFiniteDeg_add (phiInv.{0} f).2 (phiInv.{0} g).2⟩ := by rfl
/-- Evaluating `cnfAdd f g` gives `cnfEvalFin f + cnfEvalFin g` in any universe `u`. -/
@[simp, grind =] theorem cnfEvalFin_cnfAdd (f g : FiniteDegCNF) :
    cnfEvalFin.{u} (cnfAdd f g) = cnfEvalFin.{u} f + cnfEvalFin.{u} g := by
  rw [cnfEvalFin_eq_lift (cnfAdd f g), cnfEvalFin_eq_lift f, cnfEvalFin_eq_lift g,
    ← Ordinal.lift_add, cnfAdd_def, cnfEvalFin_phi]; dsimp; rw [phiInv_coe, phiInv_coe]

/-- Normalized CNF left scalar multiplication by `p : ℕ`: `Φ(p · Φ⁻¹ f)`. -/
noncomputable def cnfSMul (p : ℕ) (f : FiniteDegCNF) : FiniteDegCNF :=
  phi ⟨lexMul (p : Ordinal.{0}) (phiInv.{0} f).1,
    hasFiniteDeg_lexMul (hasFiniteDeg_natCast p) (phiInv.{0} f).2⟩
/-- Definitional formula for `cnfSMul`. -/
theorem cnfSMul_def (p : ℕ) (f : FiniteDegCNF) : cnfSMul p f =
    phi ⟨lexMul (p : Ordinal.{0}) (phiInv.{0} f).1,
      hasFiniteDeg_lexMul (hasFiniteDeg_natCast p) (phiInv.{0} f).2⟩ := by rfl
/-- Evaluating `cnfSMul p f` gives `lexMul p (cnfEvalFin f)` in any universe `u`. -/
@[simp, grind =] theorem cnfEvalFin_cnfSMul (p : ℕ) (f : FiniteDegCNF) :
    cnfEvalFin.{u} (cnfSMul p f) = lexMul (p : Ordinal.{u}) (cnfEvalFin.{u} f) := by
  rw [cnfEvalFin_eq_lift (cnfSMul p f), cnfEvalFin_eq_lift f, lexMul_def,
    ← Ordinal.lift_natCast.{u, 0} p, ← Ordinal.lift_mul, ← lexMul_def, cnfSMul_def,
    cnfEvalFin_phi]; dsimp; rw [phiInv_coe]

/-- Normalized CNF right scalar multiplication by `p : ℕ`: `Φ((Φ⁻¹ f) · p)`. -/
noncomputable def cnfRightMul (f : FiniteDegCNF) (p : ℕ) : FiniteDegCNF :=
  phi ⟨lexMul (phiInv.{0} f).1 (p : Ordinal.{0}),
    hasFiniteDeg_lexMul (phiInv.{0} f).2 (hasFiniteDeg_natCast p)⟩
/-- Definitional formula for `cnfRightMul`. -/
theorem cnfRightMul_def (f : FiniteDegCNF) (p : ℕ) : cnfRightMul f p =
    phi ⟨lexMul (phiInv.{0} f).1 (p : Ordinal.{0}),
      hasFiniteDeg_lexMul (phiInv.{0} f).2 (hasFiniteDeg_natCast p)⟩ := by rfl
/-- Evaluating `cnfRightMul f p` gives `lexMul (cnfEvalFin f) p` in any universe `u`. -/
@[simp, grind =] theorem cnfEvalFin_cnfRightMul (f : FiniteDegCNF) (p : ℕ) :
    cnfEvalFin.{u} (cnfRightMul f p) = lexMul (cnfEvalFin.{u} f) (p : Ordinal.{u}) := by
  rw [cnfEvalFin_eq_lift (cnfRightMul f p), cnfEvalFin_eq_lift f, lexMul_def,
    ← Ordinal.lift_natCast.{u, 0} p, ← Ordinal.lift_mul, ← lexMul_def, cnfRightMul_def,
    cnfEvalFin_phi]; dsimp; rw [phiInv_coe]

/-- Normalized finite list sum on `FiniteDegCNF`. -/
noncomputable def cnfListAdd (l : List FiniteDegCNF) : FiniteDegCNF := l.foldr cnfAdd 0
/-- Definitional formula for `cnfListAdd`. -/
theorem cnfListAdd_def (l : List FiniteDegCNF) : cnfListAdd l = l.foldr cnfAdd 0 := by rfl

private theorem cnfEvalFin_injective : Function.Injective cnfEvalFin.{u} :=
  fun _ _ h ↦ phiInv_injective.{u} (Subtype.ext (by simpa [phiInv_coe] using h))
/-- `cnfAdd` is associative. -/
theorem cnfAdd_assoc (f g h : FiniteDegCNF) : cnfAdd (cnfAdd f g) h = cnfAdd f (cnfAdd g h) :=
  cnfEvalFin_injective.{0} (by simp [add_assoc])
/-- Right identity for `cnfAdd`. -/
@[simp, grind =] theorem cnfAdd_zero (f : FiniteDegCNF) : cnfAdd f 0 = f :=
  cnfEvalFin_injective.{0} (by simp)
/-- Left identity for `cnfAdd`. -/
@[simp, grind =] theorem zero_cnfAdd (f : FiniteDegCNF) : cnfAdd 0 f = f :=
  cnfEvalFin_injective.{0} (by simp)
/-- `cnfAdd f g = 0` iff `f = 0` and `g = 0`. -/
@[simp, grind =] theorem cnfAdd_eq_zero_iff {f g : FiniteDegCNF} :
    cnfAdd f g = 0 ↔ f = 0 ∧ g = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ by simp [hf, hg]⟩
  have h0 := congrArg cnfEvalFin.{0} h
  simp only [cnfEvalFin_cnfAdd, cnfEvalFin_zero, add_eq_zero] at h0
  exact ⟨cnfEvalFin_injective.{0} (by simpa using h0.1),
    cnfEvalFin_injective.{0} (by simpa using h0.2)⟩
/-- `cnfSMul p 0 = 0`. -/
@[simp, grind =] theorem cnfSMul_zero (p : ℕ) : cnfSMul p 0 = 0 :=
  cnfEvalFin_injective.{0} (by simp)
/-- `cnfSMul 0 f = 0`. -/
@[simp, grind =] theorem zero_cnfSMul (f : FiniteDegCNF) : cnfSMul 0 f = 0 :=
  cnfEvalFin_injective.{0} (by simp)
/-- `cnfSMul 1 f = f`. -/
@[simp, grind =] theorem cnfSMul_one (f : FiniteDegCNF) : cnfSMul 1 f = f :=
  cnfEvalFin_injective.{0} (by simp)
/-- `cnfRightMul f 0 = 0`. -/
@[simp, grind =] theorem cnfRightMul_zero_right (f : FiniteDegCNF) : cnfRightMul f 0 = 0 :=
  cnfEvalFin_injective.{0} (by simp)
/-- `cnfRightMul 0 p = 0`. -/
@[simp, grind =] theorem cnfRightMul_zero_left (p : ℕ) : cnfRightMul 0 p = 0 :=
  cnfEvalFin_injective.{0} (by simp)
/-- `cnfRightMul f 1 = f`. -/
@[simp, grind =] theorem cnfRightMul_one (f : FiniteDegCNF) : cnfRightMul f 1 = f :=
  cnfEvalFin_injective.{0} (by simp)
/-- `cnfListAdd [] = 0`. -/
@[simp, grind =] theorem cnfListAdd_nil : cnfListAdd [] = 0 := by rfl
/-- `cnfListAdd (f :: l) = cnfAdd f (cnfListAdd l)`. -/
@[simp, grind =] theorem cnfListAdd_cons (f : FiniteDegCNF) (l : List FiniteDegCNF) :
    cnfListAdd (f :: l) = cnfAdd f (cnfListAdd l) := by rfl
/-- `cnfListAdd [f] = f`. -/
theorem cnfListAdd_singleton (f : FiniteDegCNF) : cnfListAdd [f] = f := by simp
/-- `cnfListAdd` distributes over list append. -/
@[simp, grind =] theorem cnfListAdd_append (l₁ l₂ : List FiniteDegCNF) :
    cnfListAdd (l₁ ++ l₂) = cnfAdd (cnfListAdd l₁) (cnfListAdd l₂) := by
  induction l₁ with | nil => simp | cons a t ih => simp [ih, cnfAdd_assoc]
/-- Evaluating `cnfListAdd l` gives `(l.map cnfEvalFin).sum` in any universe `u`. -/
@[simp, grind =] theorem cnfEvalFin_cnfListAdd (l : List FiniteDegCNF) :
    cnfEvalFin.{u} (cnfListAdd l) = (l.map cnfEvalFin.{u}).sum := by
  induction l with | nil => simp | cons a t ih => simp [ih]
/-- `cnfSMul p f` equals the `p`-fold `cnfListAdd` of `List.replicate p f`. -/
theorem cnfSMul_eq_cnfListAdd_replicate (p : ℕ) (f : FiniteDegCNF) :
    cnfSMul p f = cnfListAdd (List.replicate p f) := by
  apply cnfEvalFin_injective.{0}; induction p with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, cnfListAdd_cons, cnfEvalFin_cnfAdd, ← ih, cnfEvalFin_cnfSMul,
      cnfEvalFin_cnfSMul, show k + 1 = 1 + k from Nat.add_comm k 1, Nat.cast_add, Nat.cast_one,
      add_lexMul, lexMul_one_left]

/-- `cnfEvalFin` of `bsd (cnfAdd f g)` equals `condenseOrd (cnfEvalFin f + cnfEvalFin g)`. -/
theorem cnfEvalFin_bsd_cnfAdd (f g : FiniteDegCNF) :
    cnfEvalFin.{u} (bsd (cnfAdd f g)) = condenseOrd (cnfEvalFin.{u} f + cnfEvalFin.{u} g) := by
  rw [cnfEvalFin_bsd, cnfEvalFin_cnfAdd]
/-- Connecting `bsd (cnfAdd f g)` to `condenseOrd` on ordinals via `phi`. -/
theorem bsd_cnfAdd_eq (f g : FiniteDegCNF) : bsd (cnfAdd f g) = phi
    ⟨condenseOrd (cnfEvalFin.{u} f + cnfEvalFin.{u} g),
      (hasFiniteDeg_add (hasFiniteDeg_cnfEvalFin f) (hasFiniteDeg_cnfEvalFin g)).condenseOrd⟩ :=
  cnfEvalFin_injective.{u} (by rw [cnfEvalFin_bsd_cnfAdd, cnfEvalFin_phi])
/-- `cnfEvalFin` of `bsd (cnfSMul p f)` equals `condenseOrd (lexMul p (cnfEvalFin f))`. -/
theorem cnfEvalFin_bsd_cnfSMul (p : ℕ) (f : FiniteDegCNF) :
    cnfEvalFin.{u} (bsd (cnfSMul p f)) =
      condenseOrd (lexMul (p : Ordinal.{u}) (cnfEvalFin.{u} f)) := by
  rw [cnfEvalFin_bsd, cnfEvalFin_cnfSMul]
/-- Connecting `bsd (cnfSMul p f)` to `condenseOrd` on ordinals via `phi`. -/
theorem bsd_cnfSMul_eq (p : ℕ) (f : FiniteDegCNF) : bsd (cnfSMul p f) = phi
    ⟨condenseOrd (lexMul (p : Ordinal.{u}) (cnfEvalFin.{u} f)),
      (hasFiniteDeg_lexMul (hasFiniteDeg_natCast p) (hasFiniteDeg_cnfEvalFin f)).condenseOrd⟩ :=
  cnfEvalFin_injective.{u} (by rw [cnfEvalFin_bsd_cnfSMul, cnfEvalFin_phi])
/-- `cnfEvalFin` of `bsd (cnfRightMul f p)` equals `condenseOrd (lexMul (cnfEvalFin f) p)`. -/
theorem cnfEvalFin_bsd_cnfRightMul (f : FiniteDegCNF) (p : ℕ) :
    cnfEvalFin.{u} (bsd (cnfRightMul f p)) =
      condenseOrd (lexMul (cnfEvalFin.{u} f) (p : Ordinal.{u})) := by
  rw [cnfEvalFin_bsd, cnfEvalFin_cnfRightMul]
/-- Connecting `bsd (cnfRightMul f p)` to `condenseOrd` on ordinals via `phi`. -/
theorem bsd_cnfRightMul_eq (f : FiniteDegCNF) (p : ℕ) : bsd (cnfRightMul f p) = phi
    ⟨condenseOrd (lexMul (cnfEvalFin.{u} f) (p : Ordinal.{u})),
      (hasFiniteDeg_lexMul (hasFiniteDeg_cnfEvalFin f) (hasFiniteDeg_natCast p)).condenseOrd⟩ :=
  cnfEvalFin_injective.{u} (by rw [cnfEvalFin_bsd_cnfRightMul, cnfEvalFin_phi])
/-- `cnfEvalFin` of `bsd (cnfListAdd l)` equals `condenseOrd (l.map cnfEvalFin).sum`. -/
theorem cnfEvalFin_bsd_cnfListAdd (l : List FiniteDegCNF) :
    cnfEvalFin.{u} (bsd (cnfListAdd l)) = condenseOrd (l.map cnfEvalFin.{u}).sum := by
  rw [cnfEvalFin_bsd, cnfEvalFin_cnfListAdd]
/-- Connecting `bsd (cnfListAdd l)` to `condenseOrd` on ordinals via `phi`. -/
theorem bsd_cnfListAdd_eq (l : List FiniteDegCNF) : bsd (cnfListAdd l) = phi
    ⟨condenseOrd (l.map cnfEvalFin.{u}).sum, (hasFiniteDeg_list_sum fun _ h ↦ by
      rcases List.mem_map.mp h with ⟨g, _, rfl⟩; exact hasFiniteDeg_cnfEvalFin g).condenseOrd⟩ :=
  cnfEvalFin_injective.{u} (by rw [cnfEvalFin_bsd_cnfListAdd, cnfEvalFin_phi])

/-- When every exponent in `g` is `≤` every exponent in `f`, `cnfAdd f g = f + g`. -/
theorem cnfAdd_eq_add_of_support_le {f g : FiniteDegCNF}
    (h : ∀ i ∈ f.support, ∀ j ∈ g.support, j ≤ i) : cnfAdd f g = f + g := by
  apply cnfEvalFin_injective.{0}; rw [cnfEvalFin_cnfAdd, cnfEvalFin_def, cnfEvalFin_def,
    cnfEvalFin_def, Finsupp.mapDomain_add, Ordinal.cnfEval_add]
  intro e₁ he₁ e₂ he₂; classical
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support he₁) with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support he₂) with ⟨j, hj, rfl⟩
  exact Nat.cast_le.mpr (h i hi j hj)
private lemma cnfEvalFin_add_of_support_le {f g : FiniteDegCNF}
    (h : ∀ i ∈ f.support, ∀ j ∈ g.support, j ≤ i) :
    cnfEvalFin.{0} (f + g) = cnfEvalFin.{0} f + cnfEvalFin.{0} g := by
  rw [← cnfAdd_eq_add_of_support_le h, cnfEvalFin_cnfAdd]
private lemma mem_filter_lt {m j : ℕ} {u : FiniteDegCNF}
    (hj : j ∈ (u.filter (· < m)).support) : j < m := by
  by_contra h; exact absurd (by simp [h]) (Finsupp.mem_support_iff.mp hj)
private lemma mem_filter_gt {m j : ℕ} {u : FiniteDegCNF}
    (hj : j ∈ (u.filter (m < ·)).support) : m < j := by
  by_contra h; exact absurd (by simp [h]) (Finsupp.mem_support_iff.mp hj)

/-- Explicit coefficient-wise formula for `cnfAdd f g` (exact for all `f, g`). -/
theorem cnfAdd_apply (f g : FiniteDegCNF) (i : ℕ) :
    cnfAdd f g i = if cnfDeg g < i then f i else if i = cnfDeg g then f i + g i else g i := by
  classical
  by_cases hg : g = 0
  · subst hg; cases i <;> simp
  · let m := cnfDeg g
    let fhi := f.filter (m < ·); let flo := f.filter (· < m); let glo := g.filter (· < m)
    let h := fhi + (Finsupp.single m (f m + g m) + glo)
    have hf_split : f = fhi + (Finsupp.single m (f m) + flo) := by
      ext j; simp only [fhi, flo, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
      rcases lt_trichotomy j m with hjm | rfl | hmj
      · simp [hjm, hjm.not_gt, hjm.ne']
      · simp
      · simp [hmj, hmj.not_gt, hmj.ne]
    have hg_split : g = Finsupp.single m (g m) + glo := by
      ext j; simp only [glo, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
      rcases lt_trichotomy j m with hjm | rfl | hmj
      · simp [hjm, hjm.ne']
      · simp
      · simp [hmj.not_gt, hmj.ne, apply_eq_zero_of_cnfDeg_lt hmj]
    have hflo_lt : cnfEvalFin.{0} flo < (Ordinal.omega0 : Ordinal.{0}) ^ m := by
      rw [← Ordinal.opow_natCast, cnfEvalFin_def]; apply Ordinal.cnfEval_lt_opow; intro e he
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support he) with ⟨j, hj, rfl⟩
      exact Nat.cast_lt.mpr (mem_filter_lt hj)
    have hlo : ∀ (k : ℕ) (u : FiniteDegCNF), (∀ j ∈ u.support, j < m) →
        ∀ a ∈ (Finsupp.single m k).support, ∀ b ∈ u.support, b ≤ a := fun k u hu a ha b hb ↦ by
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha)]; exact (hu b hb).le
    have hhi : ∀ (u : FiniteDegCNF), (∀ j ∈ u.support, j ≤ m) →
        ∀ a ∈ fhi.support, ∀ b ∈ u.support, b ≤ a := fun u hu a ha b hb ↦
      (hu b hb).trans (mem_filter_gt ha).le
    have hu_le : ∀ (k : ℕ) (u : FiniteDegCNF), (∀ j ∈ u.support, j < m) →
        ∀ b ∈ (Finsupp.single m k + u).support, b ≤ m := fun k u hu b hb ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
      · exact (hu b h2).le
    have heq : cnfAdd f g = h := by
      apply cnfEvalFin_injective.{0}; rw [cnfEvalFin_cnfAdd]
      conv_lhs => rw [hf_split, hg_split,
        cnfEvalFin_add_of_support_le (hhi _ (hu_le _ _ fun _ ↦ mem_filter_lt)),
        cnfEvalFin_add_of_support_le (hlo _ _ fun _ ↦ mem_filter_lt),
        cnfEvalFin_add_of_support_le (hlo _ _ fun _ ↦ mem_filter_lt)]
      rw [cnfEvalFin_add_of_support_le (hhi _ (hu_le _ _ fun _ ↦ mem_filter_lt)),
        cnfEvalFin_add_of_support_le (hlo _ _ fun _ ↦ mem_filter_lt)]
      simp only [cnfEvalFin_single]
      dsimp only [m]
      rw [add_assoc (cnfEvalFin.{0} fhi), add_assoc (lexMul (f (cnfDeg g) : Ordinal.{0}) _),
        ← add_assoc (cnfEvalFin.{0} flo),
        add_lexMul_omega0_pow_of_lt_opow hflo_lt (apply_cnfDeg_pos hg).ne',
        ← add_assoc (lexMul (f (cnfDeg g) : Ordinal.{0}) _),
        ← add_lexMul, ← Nat.cast_add]
    rw [heq]; dsimp only [h, fhi, flo, glo, m]
    simp only [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
    rcases lt_trichotomy i (cnfDeg g) with him | him | hmi
    · simp [him, him.not_gt, him.ne, him.ne']
    · subst him; simp
    · simp [hmi, hmi.not_gt, hmi.ne]

/-- Degree of `cnfAdd f g` equals `max (cnfDeg f) (cnfDeg g)`. -/
@[simp, grind =] theorem cnfDeg_cnfAdd (f g : FiniteDegCNF) :
    cnfDeg (cnfAdd f g) = max (cnfDeg f) (cnfDeg g) := by
  by_cases hf : f = 0
  · subst hf; simp
  · by_cases hg : g = 0
    · subst hg; simp
    · apply le_antisymm
      · rw [cnfDeg_le_iff]; intro i hi; rw [Finsupp.mem_support_iff, cnfAdd_apply] at hi
        split_ifs at hi with h1 h2
        · exact le_max_of_le_left (le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr hi))
        · exact h2 ▸ le_max_right _ _
        · exact le_max_of_le_right (le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr hi))
      · have hg_le : cnfDeg g ≤ cnfDeg (cnfAdd f g) :=
          le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr (by
            rw [cnfAdd_apply]; simp [(apply_cnfDeg_pos hg).ne']))
        rcases le_or_gt (cnfDeg f) (cnfDeg g) with hfg | hgf
        · exact max_le (hfg.trans hg_le) hg_le
        · exact max_le (le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr (by
            rw [cnfAdd_apply]; simp [hgf, (apply_cnfDeg_pos hf).ne']))) hg_le

/-- Adding two degree-`0` monomials via `cnfAdd` adds their coefficients. -/
@[simp, grind =] theorem cnfAdd_single_zero (a b : ℕ) :
    cnfAdd (Finsupp.single 0 a) (Finsupp.single 0 b) = Finsupp.single 0 (a + b) := by
  ext i; cases i <;> by_cases hb : b = 0 <;> simp [cnfAdd_apply, hb]

end CNFNormalizationOps

section ScalarTimesAlpha

/-- Scalar multiplication formula (`\label{scalar times alpha formula}`, L725–743): for any
finite-degree `α` and `1 ≤ p`, `p α = (p - 1) a_n ω^n + α = p a_n ω^n + tail(α)`. -/
theorem lexMul_natCast_eq_of_hasFiniteDeg {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    {p : ℕ} (hp : 1 ≤ p) :
    lexMul (p : Ordinal.{u}) α =
      lexMul (((p - 1) * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
        ((Ordinal.omega0 : Ordinal.{u}) ^ finOrdDeg α) + α ∧
    lexMul (p : Ordinal.{u}) α =
      lexMul ((p * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
        ((Ordinal.omega0 : Ordinal.{u}) ^ finOrdDeg α) +
        (if finOrdDeg α = 0 then 0
          else finDegSum (fun i ↦ Ordinal.cnfCoeff α (i : Ordinal.{u})) (finOrdDeg α - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
  have hinit := lexMul_natCast_initial_segment_eq hα k
  have hsplit : α = lexMul (Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : Ordinal.{u})
      ((Ordinal.omega0 : Ordinal.{u}) ^ finOrdDeg α) +
      (if finOrdDeg α = 0 then 0
        else finDegSum (fun i ↦ Ordinal.cnfCoeff α (i : Ordinal.{u})) (finOrdDeg α - 1)) := by
    have hαeq := eq_finDegSum_of_hasFiniteDeg hα
    cases hdeg : finOrdDeg α with
    | zero => simpa [hdeg] using hαeq
    | succ m =>
      rw [ite_false_of (Nat.succ_ne_zero m), Nat.add_sub_cancel]; conv_lhs => rw [hαeq, hdeg]
      exact finDegSum_succ _ m
  have h2 : lexMul ((k + 1 : ℕ) : Ordinal.{u}) α =
      lexMul (((k + 1) * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
        ((Ordinal.omega0 : Ordinal.{u}) ^ finOrdDeg α) +
        (if finOrdDeg α = 0 then 0
          else finDegSum (fun i ↦ Ordinal.cnfCoeff α (i : Ordinal.{u})) (finOrdDeg α - 1)) := by
    rw [lexMul_natCast_succ]; conv_lhs => rhs; rw [hsplit]
    rw [← add_assoc, ← hinit]
  refine ⟨?_, h2⟩; rw [h2]; conv_rhs => rhs; rw [hsplit]
  rw [← add_assoc, ← add_lexMul, ← Nat.cast_add, Nat.succ_eq_add_one, Nat.add_sub_cancel,
    Nat.add_one_mul]

/-- CNF scalar formula: for `1 ≤ p`,
`cnfSMul p f = cnfAdd (Finsupp.single (cnfDeg f) ((p - 1) * f (cnfDeg f))) f`. -/
theorem cnfSMul_eq_cnfAdd_single {p : ℕ} (hp : 1 ≤ p) (f : FiniteDegCNF) :
    cnfSMul p f = cnfAdd (Finsupp.single (cnfDeg f) ((p - 1) * f (cnfDeg f))) f := by
  apply cnfEvalFin_injective.{0}
  rw [cnfEvalFin_cnfSMul, cnfEvalFin_cnfAdd, cnfEvalFin_single]
  simpa using (lexMul_natCast_eq_of_hasFiniteDeg (hasFiniteDeg_cnfEvalFin f) hp).1

/-- Coefficient-wise formula for `cnfSMul p f` when `1 ≤ p`. -/
theorem cnfSMul_apply {p : ℕ} (hp : 1 ≤ p) (f : FiniteDegCNF) (i : ℕ) :
    cnfSMul p f i = if i = cnfDeg f then p * f i else f i := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [cnfSMul_eq_cnfAdd_single hp, cnfAdd_apply, Finsupp.single_apply]
    rcases lt_trichotomy i (cnfDeg f) with hid | hid | hdi
    · simp [hid.not_gt, hid.ne]
    · subst hid; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
      simp [Nat.add_one_mul]
    · simp [hdi, hdi.ne, apply_eq_zero_of_cnfDeg_lt hdi]

/-- `cnfDeg (cnfSMul p f) = cnfDeg f` whenever `1 ≤ p`. -/
@[simp, grind =] theorem cnfDeg_cnfSMul {p : ℕ} (hp : 1 ≤ p) (f : FiniteDegCNF) :
    cnfDeg (cnfSMul p f) = cnfDeg f := by
  by_cases hf : f = 0
  · subst hf; simp
  · apply le_antisymm
    · rw [cnfDeg_le_iff]; intro i hi; rw [Finsupp.mem_support_iff, cnfSMul_apply hp] at hi
      split_ifs at hi with h
      · exact h.le
      · exact le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr hi)
    · exact le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr (by
        rw [cnfSMul_apply hp]; simp [(Nat.mul_pos hp (apply_cnfDeg_pos hf)).ne']))

/-- `IsLimitCNF (cnfSMul p f) ↔ IsLimitCNF f` when `1 ≤ p`. -/
theorem isLimitCNF_cnfSMul_iff {p : ℕ} (hp : 1 ≤ p) {f : FiniteDegCNF} :
    IsLimitCNF (cnfSMul p f) ↔ IsLimitCNF f := by
  rw [isLimitCNF_iff, isLimitCNF_iff, cnfSMul_apply hp]; split_ifs
  · exact mul_eq_zero_iff_left (Nat.one_le_iff_ne_zero.mp hp)
  · rfl

/-- `IsPosLimitCNF (cnfSMul p f) ↔ IsPosLimitCNF f` when `1 ≤ p`. -/
theorem isPosLimitCNF_cnfSMul_iff {p : ℕ} (hp : 1 ≤ p) {f : FiniteDegCNF} :
    IsPosLimitCNF (cnfSMul p f) ↔ IsPosLimitCNF f := by
  rw [isPosLimitCNF_iff, isPosLimitCNF_iff, ← isLimitCNF_iff, ← isLimitCNF_iff,
    isLimitCNF_cnfSMul_iff hp]
  refine ⟨fun ⟨hne, h0⟩ ↦ ⟨fun hf ↦ by simp [hf] at hne, h0⟩, fun ⟨hne, h0⟩ ↦ ⟨fun hmul ↦ ?_, h0⟩⟩
  have h := congrArg cnfEvalFin.{0} hmul
  simp only [cnfEvalFin_cnfSMul, cnfEvalFin_zero, lexMul_def, mul_eq_zero] at h
  rcases h with h0' | hp0
  · exact hne (cnfEvalFin_injective.{0} (by simpa using h0'))
  · exact (Nat.one_le_iff_ne_zero.mp hp) (Nat.cast_eq_zero.mp hp0)

/-- Left multiplication by a positive natural number preserves `Order.IsSuccLimit`. -/
theorem isSuccLimit_lexMul_natCast {α : Ordinal.{u}} (hlim : Order.IsSuccLimit α)
    {p : ℕ} (hp : 0 < p) : Order.IsSuccLimit (lexMul (p : Ordinal.{u}) α) := by
  rw [lexMul_def]
  exact Ordinal.isSuccLimit_mul_left hlim
    (pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne'))

end ScalarTimesAlpha

section ScalarTimesDerivative

/-- General CNF formula for `bsd (cnfSMul p f)` when `1 ≤ cnfDeg f` and `0 < p`. -/
theorem bsd_cnfSMul_eq_cnfAdd_single {f : FiniteDegCNF} (hf : 1 ≤ cnfDeg f) {p : ℕ} (hp : 0 < p) :
    bsd (cnfSMul p f) =
      cnfAdd (Finsupp.single (cnfDeg f - 1) ((p - 1) * f (cnfDeg f))) (bsd f) := by
  have h0 : cnfSMul p f 0 = f 0 := by
    rw [cnfSMul_apply hp, ite_false_of (p := 0 = cnfDeg f) (by omega)]
  ext i; rw [cnfAdd_apply, cnfDeg_bsd, Finsupp.single_apply]; cases i with
  | zero =>
    rw [bsd_apply_zero, bsd_apply_zero, h0, cnfSMul_apply hp _ 1]
    rcases Nat.lt_or_eq_of_le hf with hgt | heq
    · rw [ite_false_of (p := 1 = cnfDeg f) (by omega),
        ite_false_of (p := cnfDeg f - 1 < 0) (Nat.not_lt_zero _),
        ite_false_of (p := 0 = cnfDeg f - 1) (by omega)]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [← heq, ite_true_of (p := 1 = 1) rfl, Nat.sub_self,
        ite_false_of (p := 0 < 0) (Nat.lt_irrefl 0), ite_true_of (p := 0 = 0) rfl,
        Nat.succ_sub_one, Nat.succ_eq_add_one]; simp [Nat.add_one_mul]; omega
  | succ j =>
    rw [bsd_apply_succ, bsd_apply_succ, cnfSMul_apply hp _ (j + 2)]
    rcases lt_trichotomy (j + 1) (cnfDeg f - 1) with hlt | heq | hgt
    · rw [ite_false_of (p := j + 2 = cnfDeg f) (by omega),
        ite_false_of (p := cnfDeg f - 1 < j + 1) (by omega),
        ite_false_of (p := j + 1 = cnfDeg f - 1) hlt.ne]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [ite_true_of (p := j + 2 = cnfDeg f) (by omega),
        ite_false_of (p := cnfDeg f - 1 < j + 1) (by omega),
        ite_true_of (p := j + 1 = cnfDeg f - 1) heq,
        ite_true_of (p := cnfDeg f - 1 = j + 1) heq.symm,
        show j + 2 = cnfDeg f by omega, Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.add_one_mul]
    · rw [ite_false_of (p := j + 2 = cnfDeg f) (by omega),
        ite_true_of (p := cnfDeg f - 1 < j + 1) hgt,
        ite_false_of (p := cnfDeg f - 1 = j + 1) hgt.ne,
        apply_eq_zero_of_cnfDeg_lt (by omega : cnfDeg f < j + 2)]

/-- General ordinal formula for `condenseOrd (p α)` when `1 ≤ finOrdDeg α` and `0 < p`. -/
theorem condenseOrd_lexMul_natCast_eq_add_condenseOrd {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : 1 ≤ finOrdDeg α) {p : ℕ} (hp : 0 < p) :
    condenseOrd (lexMul (p : Ordinal.{u}) α) =
      lexMul (((p - 1) * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
        ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg α - 1)) + condenseOrd α := by
  have hc := congrArg cnfEvalFin.{u}
    (bsd_cnfSMul_eq_cnfAdd_single (f := phi ⟨α, hα⟩) (by simpa using hdeg) hp)
  rwa [cnfEvalFin_bsd_cnfSMul, cnfEvalFin_cnfAdd, cnfEvalFin_single, cnfEvalFin_bsd,
    cnfEvalFin_phi, cnfDeg_phi, phi_apply] at hc

/-- Part (1) of `\label{scalar times derivative of alpha}` on `FiniteDegCNF`: when
`2 ≤ cnfDeg f` and `0 < p`, `bsd (cnfSMul p f) = cnfSMul p (bsd f)` and both equal
`(p - 1) a_n ω^{n - 1} + bsd f`. -/
theorem bsd_cnfSMul_of_two_le_deg {f : FiniteDegCNF} (hf : 2 ≤ cnfDeg f) {p : ℕ} (hp : 0 < p) :
    bsd (cnfSMul p f) = cnfSMul p (bsd f) ∧
      cnfSMul p (bsd f) =
        cnfAdd (Finsupp.single (cnfDeg f - 1) ((p - 1) * f (cnfDeg f))) (bsd f) := by
  have h1 : bsd (cnfSMul p f) = cnfSMul p (bsd f) := by
    have h0 : cnfSMul p f 0 = f 0 := by
      rw [cnfSMul_apply hp, ite_false_of (p := 0 = cnfDeg f) (by omega)]
    have h1' : cnfSMul p f 1 = f 1 := by
      rw [cnfSMul_apply hp, ite_false_of (p := 1 = cnfDeg f) (by omega)]
    ext i; cases i with
    | zero =>
      rw [bsd_apply_zero, h0, h1', cnfSMul_apply hp _ 0, cnfDeg_bsd,
        ite_false_of (p := 0 = cnfDeg f - 1) (by omega), bsd_apply_zero]
    | succ j =>
      rw [bsd_apply_succ, cnfSMul_apply hp _ (j + 2), cnfSMul_apply hp _ (j + 1), cnfDeg_bsd,
        bsd_apply_succ]
      by_cases hj : j + 1 = cnfDeg f - 1 <;>
        simp [hj, show (j + 2 = cnfDeg f) ↔ (j + 1 = cnfDeg f - 1) from by omega]
  exact ⟨h1, h1.symm.trans (bsd_cnfSMul_eq_cnfAdd_single (by omega) hp)⟩

/-- Ordinal form of `\label{scalar times derivative of alpha}` (1): for `2 ≤ finOrdDeg α` and
`0 < p`, `condenseOrd (p α) = p (condenseOrd α) = (p - 1) a_n ω^{n - 1} + condenseOrd α`. -/
theorem condenseOrd_lexMul_natCast_of_two_le_deg {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : 2 ≤ finOrdDeg α) {p : ℕ} (hp : 0 < p) :
    condenseOrd (lexMul (p : Ordinal.{u}) α) = lexMul (p : Ordinal.{u}) (condenseOrd α) ∧
      lexMul (p : Ordinal.{u}) (condenseOrd α) =
        lexMul (((p - 1) * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
          ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg α - 1)) + condenseOrd α := by
  have h1 := congrArg cnfEvalFin.{u}
    (bsd_cnfSMul_of_two_le_deg (by simpa using hdeg : 2 ≤ cnfDeg (phi ⟨α, hα⟩)) hp).1
  rw [cnfEvalFin_bsd_cnfSMul, cnfEvalFin_cnfSMul, cnfEvalFin_bsd, cnfEvalFin_phi] at h1
  exact ⟨h1, h1.symm.trans (condenseOrd_lexMul_natCast_eq_add_condenseOrd hα (by omega) hp)⟩

/-- Part (2) of `\label{scalar times derivative of alpha}` on `FiniteDegCNF`: when `cnfDeg f = 1`
and `0 < p`, `bsd (cnfSMul p f) = (p - 1) f(1) + bsd f` and `cnfSMul p (bsd f)` exceeds
`bsd (cnfSMul p f)` by the constant `(p - 1) * c_f`. -/
theorem bsd_cnfSMul_of_deg_one {f : FiniteDegCNF} (hf : cnfDeg f = 1) {p : ℕ} (hp : 0 < p) :
    bsd (cnfSMul p f) = cnfAdd (Finsupp.single (cnfDeg f - 1) ((p - 1) * f (cnfDeg f))) (bsd f) ∧
      cnfSMul p (bsd f) =
        cnfAdd (bsd (cnfSMul p f)) (Finsupp.single 0 ((p - 1) * (if f 0 = 0 then 0 else 1))) := by
  refine ⟨bsd_cnfSMul_eq_cnfAdd_single (by omega) hp, ?_⟩
  have hdeg_bsd : cnfDeg (bsd f) = 0 := by simp [hf]
  have hdeg_s : cnfDeg (Finsupp.single 0 ((p - 1) * (if f 0 = 0 then 0 else 1))) = 0 := by
    by_cases hc : (p - 1) * (if f 0 = 0 then 0 else 1) = 0
    · simp [hc]
    · exact cnfDeg_single hc
  ext i; cases i with
  | zero =>
    rw [cnfSMul_apply hp _ 0, hdeg_bsd, ite_true_of rfl, cnfAdd_apply, bsd_apply_zero,
      bsd_apply_zero, cnfSMul_apply hp _ 1, cnfSMul_apply hp _ 0, hf, ite_true_of rfl,
      ite_false_of Nat.zero_ne_one, hdeg_s, ite_false_of (Nat.not_lt_zero _), ite_true_of rfl,
      Finsupp.single_eq_same]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    by_cases hf0 : f 0 = 0
    · simp [hf0]
    · simp only [hf0, ↓reduceIte, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
  | succ j =>
    rw [cnfSMul_apply hp _ (j + 1), hdeg_bsd, ite_false_of (Nat.succ_ne_zero j), cnfAdd_apply,
      hdeg_s, ite_true_of (Nat.succ_pos j),
      apply_eq_zero_of_cnfDeg_lt (by omega : cnfDeg (bsd f) < j + 1),
      apply_eq_zero_of_cnfDeg_lt (by rw [cnfDeg_bsd, cnfDeg_cnfSMul hp, hf]; omega)]

/-- Existential constant-difference phrasing for degree `1`
(`\label{scalar times derivative of alpha}` (2)). -/
theorem bsd_cnfSMul_deg_one_exists_const {f : FiniteDegCNF} (hf : cnfDeg f = 1)
    {p : ℕ} (hp : 0 < p) :
    ∃ k : ℕ, cnfSMul p (bsd f) =
      cnfAdd (cnfAdd (Finsupp.single (cnfDeg f - 1) ((p - 1) * f (cnfDeg f))) (bsd f))
        (Finsupp.single 0 k) :=
  ⟨_, by rw [← (bsd_cnfSMul_of_deg_one hf hp).1, (bsd_cnfSMul_of_deg_one hf hp).2]⟩

/-- Ordinal form of `\label{scalar times derivative of alpha}` (2): for `finOrdDeg α = 1` and
`0 < p`, `condenseOrd (p α) = (p - 1) a_1 + condenseOrd α` and
`p (condenseOrd α) = condenseOrd (p α) + (p - 1) c_α`. -/
theorem condenseOrd_lexMul_natCast_of_deg_one {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : finOrdDeg α = 1) {p : ℕ} (hp : 0 < p) :
    condenseOrd (lexMul (p : Ordinal.{u}) α) =
      lexMul (((p - 1) * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
        ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg α - 1)) + condenseOrd α ∧
      lexMul (p : Ordinal.{u}) (condenseOrd α) =
        condenseOrd (lexMul (p : Ordinal.{u}) α) +
          (((p - 1) * (if Ordinal.cnfCoeff α 0 = 0 then 0 else 1) : ℕ) : Ordinal.{u}) := by
  refine ⟨condenseOrd_lexMul_natCast_eq_add_condenseOrd hα (by omega) hp, ?_⟩
  have h2 := congrArg cnfEvalFin.{u}
    (bsd_cnfSMul_of_deg_one (by simpa using hdeg : cnfDeg (phi ⟨α, hα⟩) = 1) hp).2
  rwa [cnfEvalFin_cnfSMul, cnfEvalFin_cnfAdd, cnfEvalFin_bsd_cnfSMul, cnfEvalFin_bsd,
    cnfEvalFin_single, pow_zero, lexMul_one_right, cnfEvalFin_phi, phi_apply] at h2

/-- Explicit failure witness for `bsd (p α) = p bsd(α)` in degree `1` when `a_0 ≠ 0` and `2 ≤ p`
(L772–773). -/
theorem bsd_cnfSMul_ne_cnfSMul_bsd_of_deg_one {f : FiniteDegCNF} (hf : cnfDeg f = 1)
    (hf0 : f 0 ≠ 0) {p : ℕ} (hp : 2 ≤ p) : bsd (cnfSMul p f) ≠ cnfSMul p (bsd f) := by
  intro heq; have h2 := (bsd_cnfSMul_of_deg_one hf (Nat.zero_lt_of_lt hp)).2
  rw [← heq] at h2; have h0 := DFunLike.congr_fun h2 0; rw [cnfAdd_apply] at h0
  have hc : (p - 1) * (if f 0 = 0 then 0 else 1) ≠ 0 := by simp [hf0]; omega
  rw [cnfDeg_single hc, ite_false_of (Nat.not_lt_zero _), ite_true_of rfl,
    Finsupp.single_eq_same] at h0
  simp only [hf0, ↓reduceIte, Nat.mul_one] at h0; omega

/-- Ordinal failure witness for `condenseOrd (p α) = p (condenseOrd α)` in degree `1` when
`a_0 ≠ 0` and `2 ≤ p`. -/
theorem condenseOrd_lexMul_ne_of_deg_one {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    (hdeg : finOrdDeg α = 1) (h0 : Ordinal.cnfCoeff α 0 ≠ 0) {p : ℕ} (hp : 2 ≤ p) :
    condenseOrd (lexMul (p : Ordinal.{u}) α) ≠ lexMul (p : Ordinal.{u}) (condenseOrd α) := by
  intro heq; have h := (condenseOrd_lexMul_natCast_of_deg_one hα hdeg (Nat.zero_lt_of_lt hp)).2
  rw [← heq] at h
  have hc : 0 < (p - 1) * (if Ordinal.cnfCoeff α 0 = 0 then 0 else 1) := by simp [h0]; omega
  exact (lt_add_of_pos_right (condenseOrd (lexMul (p : Ordinal.{u}) α))
    (pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hc.ne'))).ne h

/-- On limit (or zero) CNFs (`f 0 = 0`), `bsd (cnfSMul p f) = cnfSMul p (bsd f)` for all `p`. -/
theorem bsd_cnfSMul_eq_cnfSMul_bsd_of_isLimitCNF {f : FiniteDegCNF} (hf : IsLimitCNF f) (p : ℕ) :
    bsd (cnfSMul p f) = cnfSMul p (bsd f) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hppos : 0 < p := Nat.pos_of_ne_zero hp
    by_cases hf0 : f = 0
    · subst hf0; simp
    · have hf_zero : f 0 = 0 := isLimitCNF_iff.mp hf
      have h1 : 1 ≤ cnfDeg f := by
        by_contra hlt; apply hf0; ext i; cases i with
        | zero => exact hf_zero
        | succ k => exact apply_eq_zero_of_cnfDeg_lt (by omega)
      rcases lt_or_ge (cnfDeg f) 2 with hlt | hge
      · simpa [hf_zero] using
          (bsd_cnfSMul_of_deg_one (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) h1) hppos).2.symm
      · exact (bsd_cnfSMul_of_two_le_deg hge hppos).1

/-- On limit finite-degree ordinals, `condenseOrd (p α) = p (condenseOrd α)` for all `p : ℕ`. -/
theorem condenseOrd_lexMul_natCast_of_isSuccLimit {α : Ordinal.{u}} (hlim : Order.IsSuccLimit α)
    (hα : HasFiniteDeg α) (p : ℕ) :
    condenseOrd (lexMul (p : Ordinal.{u}) α) = lexMul (p : Ordinal.{u}) (condenseOrd α) := by
  have hflim : IsLimitCNF (phi ⟨α, hα⟩) :=
    isLimitCNF_iff.mpr (isPosLimitCNF_iff.mp ((isPosLimitCNF_phi_iff ⟨α, hα⟩).mpr hlim)).2
  have h := congrArg cnfEvalFin.{u} (bsd_cnfSMul_eq_cnfSMul_bsd_of_isLimitCNF hflim p)
  rwa [cnfEvalFin_bsd_cnfSMul, cnfEvalFin_cnfSMul, cnfEvalFin_bsd, cnfEvalFin_phi] at h

end ScalarTimesDerivative

section AdditionDistribution

/-- Distribution of `bsd` over `cnfAdd` (`\label{when bsd distributes over addition}` (1)–(2)):
when either `IsPosLimitCNF f` or `2 ≤ cnfDeg g`, `bsd (cnfAdd f g) = cnfAdd (bsd f) (bsd g)`. -/
theorem bsd_cnfAdd_of_isPosLimitCNF_or_two_le_deg {f g : FiniteDegCNF}
    (h : IsPosLimitCNF f ∨ 2 ≤ cnfDeg g) : bsd (cnfAdd f g) = cnfAdd (bsd f) (bsd g) := by
  rcases h with hlim | hdeg
  · apply cnfEvalFin_injective.{0}
    have holim : Order.IsSuccLimit (cnfEvalFin.{0} f) := by
      rw [← phiInv_coe]
      exact (isPosLimitCNF_phi_iff (phiInv.{0} f)).mp (by simpa [phi_phiInv] using hlim)
    simpa [cnfEvalFin_bsd] using condenseOrd_add_of_isSuccLimit holim
  · have h0 : cnfAdd f g 0 = g 0 := by
      rw [cnfAdd_apply, ite_false_of (p := cnfDeg g < 0) (Nat.not_lt_zero _),
        ite_false_of (p := 0 = cnfDeg g) (by omega)]
    have h1 : cnfAdd f g 1 = g 1 := by
      rw [cnfAdd_apply, ite_false_of (p := cnfDeg g < 1) (by omega),
        ite_false_of (p := 1 = cnfDeg g) (by omega)]
    ext j; rw [cnfAdd_apply, cnfDeg_bsd]; cases j with
    | zero =>
      rw [bsd_apply_zero, h0, h1, ite_false_of (p := cnfDeg g - 1 < 0) (Nat.not_lt_zero _),
        ite_false_of (p := 0 = cnfDeg g - 1) (by omega), bsd_apply_zero]
    | succ j =>
      rw [bsd_apply_succ, bsd_apply_succ, bsd_apply_succ, cnfAdd_apply _ _ (j + 2)]
      rcases lt_trichotomy (j + 1) (cnfDeg g - 1) with hlt | heq | hgt
      · rw [ite_false_of (p := cnfDeg g - 1 < j + 1) (by omega),
          ite_false_of (p := j + 1 = cnfDeg g - 1) hlt.ne,
          ite_false_of (p := cnfDeg g < j + 2) (by omega),
          ite_false_of (p := j + 2 = cnfDeg g) (by omega)]
      · rw [ite_false_of (p := cnfDeg g - 1 < j + 1) (by omega),
          ite_true_of (p := j + 1 = cnfDeg g - 1) heq,
          ite_false_of (p := cnfDeg g < j + 2) (by omega),
          ite_true_of (p := j + 2 = cnfDeg g) (by omega)]
      · rw [ite_true_of (p := cnfDeg g - 1 < j + 1) hgt,
          ite_true_of (p := cnfDeg g < j + 2) (by omega)]

/-- Non-distribution shift of `+ 1`: when `g ≠ 0`,
`f 0 ≠ 0`, and `cnfDeg g ≤ 1`,
`cnfAdd (bsd (cnfAdd f g)) (single 0 1) = cnfAdd (bsd f) (bsd g)`. -/
theorem bsd_cnfAdd_add_one_of_succ_of_deg_le_one {f g : FiniteDegCNF} (hg : g ≠ 0)
    (hf0 : f 0 ≠ 0) (hgdeg : cnfDeg g ≤ 1) :
    cnfAdd (bsd (cnfAdd f g)) (Finsupp.single 0 1) = cnfAdd (bsd f) (bsd g) := by
  have hdeg_bsdg : cnfDeg (bsd g) = 0 := by simp; omega
  ext j; rw [cnfAdd_apply, cnfAdd_apply, cnfDeg_single one_ne_zero, hdeg_bsdg]
  cases j with
  | zero =>
    rw [ite_false_of (Nat.not_lt_zero _), ite_true_of rfl, ite_false_of (Nat.not_lt_zero _),
      ite_true_of rfl, Finsupp.single_eq_same, bsd_apply_zero, bsd_apply_zero, bsd_apply_zero,
      ite_false_of hf0, cnfAdd_apply _ _ 1, cnfAdd_apply _ _ 0]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgdeg with hg0 | hg1
    · have hg0_pos : g 0 ≠ 0 := by simpa [hg0] using (apply_cnfDeg_pos hg).ne'
      have hg1_0 : g 1 = 0 := apply_eq_zero_of_cnfDeg_lt (by omega)
      have hne0 : f 0 + g 0 ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hf0) _)
      simp [hg0, hg1_0, hg0_pos]
    · simp [hg1]; omega
  | succ j =>
    rw [ite_true_of (Nat.succ_pos j), ite_true_of (Nat.succ_pos j), bsd_apply_succ,
      bsd_apply_succ, cnfAdd_apply _ _ (j + 2), ite_true_of (by omega)]

/-- Exact iff characterization of `bsd (cnfAdd f g) = cnfAdd (bsd f) (bsd g)` for
nonzero `f, g`. -/
theorem bsd_cnfAdd_eq_iff {f g : FiniteDegCNF} (hf : f ≠ 0) (hg : g ≠ 0) :
    bsd (cnfAdd f g) = cnfAdd (bsd f) (bsd g) ↔ f 0 = 0 ∨ 2 ≤ cnfDeg g := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    have h1 := bsd_cnfAdd_add_one_of_succ_of_deg_le_one hg hnot.1 (by omega)
    rw [heq] at h1; have hord := congrArg cnfEvalFin.{0} h1
    rw [cnfEvalFin_cnfAdd, cnfEvalFin_single, pow_zero, lexMul_one_right, Nat.cast_one] at hord
    exact (lt_add_one (cnfEvalFin.{0} (cnfAdd (bsd f) (bsd g)))).ne hord.symm
  · rintro (hf0 | hgdeg)
    · exact bsd_cnfAdd_of_isPosLimitCNF_or_two_le_deg
        (Or.inl (isPosLimitCNF_iff.mpr ⟨hf, hf0⟩))
    · exact bsd_cnfAdd_of_isPosLimitCNF_or_two_le_deg (Or.inr hgdeg)

/-- Ordinal form of `\label{when bsd distributes over addition}`. -/
theorem condenseOrd_add_of_hasFiniteDeg {α β : Ordinal.{u}} (hαpos : 0 < α) (hβpos : 0 < β)
    (hα : HasFiniteDeg α) (hβ : HasFiniteDeg β) :
    (Order.IsSuccLimit α ∨ 2 ≤ finOrdDeg β →
      condenseOrd (α + β) = condenseOrd α + condenseOrd β) ∧
    (¬ Order.IsSuccLimit α ∧ finOrdDeg β ≤ 1 →
      condenseOrd (α + β) + 1 = condenseOrd α + condenseOrd β) := by
  let f := phi ⟨α, hα⟩; let g := phi ⟨β, hβ⟩
  have hf_ne : f ≠ 0 := by simp [f, phi_eq_zero_iff, hαpos.ne']
  have hg_ne : g ≠ 0 := by simp [g, phi_eq_zero_iff, hβpos.ne']
  have hlim : Order.IsSuccLimit α ↔ IsPosLimitCNF f := (isPosLimitCNF_phi_iff ⟨α, hα⟩).symm
  have hdeg : finOrdDeg β = cnfDeg g := (cnfDeg_phi ⟨β, hβ⟩).symm
  refine ⟨fun h ↦ ?_, fun ⟨hnotlim, hdegle⟩ ↦ ?_⟩
  · have hord := congrArg cnfEvalFin.{u} (bsd_cnfAdd_of_isPosLimitCNF_or_two_le_deg
      (h.imp hlim.mp (fun h2 ↦ hdeg ▸ h2)))
    rwa [cnfEvalFin_bsd_cnfAdd, cnfEvalFin_cnfAdd, cnfEvalFin_bsd, cnfEvalFin_bsd,
      cnfEvalFin_phi, cnfEvalFin_phi] at hord
  · have hf0 : f 0 ≠ 0 := fun h0 ↦ hnotlim (hlim.mpr (isPosLimitCNF_iff.mpr ⟨hf_ne, h0⟩))
    have hord := congrArg cnfEvalFin.{u}
      (bsd_cnfAdd_add_one_of_succ_of_deg_le_one hg_ne hf0 (hdeg ▸ hdegle))
    rwa [cnfEvalFin_cnfAdd, cnfEvalFin_bsd_cnfAdd, cnfEvalFin_single, pow_zero, lexMul_one_right,
      Nat.cast_one, cnfEvalFin_cnfAdd, cnfEvalFin_bsd, cnfEvalFin_bsd,
      cnfEvalFin_phi, cnfEvalFin_phi] at hord

/-- Sharp ordinal iff form of `\label{when bsd distributes over addition}` for positive
finite-degree ordinals. -/
theorem condenseOrd_add_eq_iff_of_hasFiniteDeg {α β : Ordinal.{u}} (hαpos : 0 < α) (hβpos : 0 < β)
    (hα : HasFiniteDeg α) (hβ : HasFiniteDeg β) :
    condenseOrd (α + β) = condenseOrd α + condenseOrd β ↔
      Order.IsSuccLimit α ∨ 2 ≤ finOrdDeg β := by
  have h := condenseOrd_add_of_hasFiniteDeg hαpos hβpos hα hβ
  refine ⟨fun heq ↦ ?_, h.1⟩
  by_contra hnot; push Not at hnot
  have h2 := h.2 ⟨hnot.1, by omega⟩; rw [heq] at h2
  exact (lt_add_one (condenseOrd α + condenseOrd β)).ne h2.symm

end AdditionDistribution

section FiniteSumsOfLimits

/-- Distribution of `bsd` over finite list sums of limit (or zero) CNFs. -/
theorem bsd_cnfListAdd_of_isLimitCNF {l : List FiniteDegCNF} (hl : ∀ f ∈ l, IsLimitCNF f) :
    bsd (cnfListAdd l) = cnfListAdd (l.map bsd) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : IsLimitCNF a := hl a List.mem_cons_self
    rw [cnfListAdd_cons, List.map_cons, cnfListAdd_cons,
      ← ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hs0 : cnfListAdd t = 0
      · simp [hs0]
      · exact bsd_cnfAdd_of_isPosLimitCNF_or_two_le_deg
          (Or.inl (isPosLimitCNF_iff.mpr ⟨ha0, isLimitCNF_iff.mp ha⟩))

/-- `Fin t`-indexed CNF version of `\label{bsd distributes over finite sums of limits}`. -/
theorem bsd_cnfListAdd_ofFn_of_isLimitCNF {t : ℕ} (f : Fin t → FiniteDegCNF)
    (hf : ∀ i, IsLimitCNF (f i)) :
    bsd (cnfListAdd (List.ofFn f)) = cnfListAdd (List.ofFn fun i ↦ bsd (f i)) := by
  rw [bsd_cnfListAdd_of_isLimitCNF (fun g hg ↦ by
    rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩; exact hf i), List.map_ofFn]; rfl

/-- Distribution of `condenseOrd` over finite list sums of limit ordinals. -/
theorem condenseOrd_list_sum_of_isSuccLimit {l : List Ordinal.{u}}
    (hl : ∀ α ∈ l, Order.IsSuccLimit α) : condenseOrd l.sum = (l.map condenseOrd).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons,
      condenseOrd_add_of_isSuccLimit (hl a List.mem_cons_self),
      ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)]

/-- `Fin t`-indexed ordinal version of `\label{bsd distributes over finite sums of limits}`. -/
theorem condenseOrd_sum_ofFn_of_isSuccLimit {t : ℕ} (α : Fin t → Ordinal.{u})
    (hα : ∀ i, Order.IsSuccLimit (α i) ∧ HasFiniteDeg (α i)) :
    condenseOrd (List.ofFn α).sum = (List.ofFn fun i ↦ condenseOrd (α i)).sum := by
  rw [condenseOrd_list_sum_of_isSuccLimit (fun a ha ↦ by
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact (hα i).1), List.map_ofFn]; rfl

end FiniteSumsOfLimits

section LinearityOnDegTwoLimits

/-- Linearity of `bsd` on CNFs of degree `≥ 2` when `f` is a positive limit CNF
(`\label{bsd is linear on limit ordinals of finite degree at least 2}`, generalized so only
`f` need be a limit CNF). -/
theorem bsd_linear_of_isPosLimitCNF_of_two_le_deg {f g : FiniteDegCNF}
    (hf : IsPosLimitCNF f) (hfdeg : 2 ≤ cnfDeg f) (hgdeg : 2 ≤ cnfDeg g)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) =
      cnfAdd (cnfSMul p (bsd f)) (cnfSMul q (bsd g)) := by
  have hpf : IsPosLimitCNF (cnfSMul p f) := (isPosLimitCNF_cnfSMul_iff hp).mpr hf
  rw [bsd_cnfAdd_of_isPosLimitCNF_or_two_le_deg (Or.inl hpf),
    (bsd_cnfSMul_of_two_le_deg hfdeg hp).1, (bsd_cnfSMul_of_two_le_deg hgdeg hq).1]

/-- Ordinal form of `\label{bsd is linear on limit ordinals of finite degree at least 2}`
(generalized so only `α` need be a limit ordinal). -/
theorem condenseOrd_linear_of_isSuccLimit_of_two_le_deg {α β : Ordinal.{u}}
    (hαlim : Order.IsSuccLimit α) (hαfin : HasFiniteDeg α) (hβfin : HasFiniteDeg β)
    (hαdeg : 2 ≤ finOrdDeg α) (hβdeg : 2 ≤ finOrdDeg β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    condenseOrd (lexMul (p : Ordinal.{u}) α + lexMul (q : Ordinal.{u}) β) =
      lexMul (p : Ordinal.{u}) (condenseOrd α) + lexMul (q : Ordinal.{u}) (condenseOrd β) := by
  rw [condenseOrd_add_of_isSuccLimit (isSuccLimit_lexMul_natCast hαlim hp),
    (condenseOrd_lexMul_natCast_of_two_le_deg hαfin hαdeg hp).1,
    (condenseOrd_lexMul_natCast_of_two_le_deg hβfin hβdeg hq).1]

private lemma finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → FiniteDegCNF) (k : ℕ) :
    (s.sum g) k = s.sum fun i ↦ g i k := by
  classical
  induction s using Finset.induction with | empty => simp | insert a s _ _ => simp [*]

private lemma finset_Ico_sum_single_apply {a b k : ℕ} (ha : 1 ≤ a) (c : ℕ → ℕ) :
    ((Finset.Ico a b).sum fun i ↦ Finsupp.single (i - 1) (c i)) k =
      if a ≤ k + 1 ∧ k + 1 < b then c (k + 1) else 0 := by
  rw [finset_sum_apply]; split_ifs with hk
  · rw [Finset.sum_eq_single (k + 1)]
    · simp
    · intro i hi hne; have hai : a ≤ i := (Finset.mem_Ico.mp hi).1
      exact Finsupp.single_eq_of_ne (by omega)
    · exact fun h ↦ absurd (Finset.mem_Ico.mpr hk) h
  · rw [Finset.sum_eq_zero]; intro i hi
    obtain ⟨hai, _⟩ := Finset.mem_Ico.mp hi; exact Finsupp.single_eq_of_ne (by omega)

private lemma support_finset_Ico_sum_single {a b : ℕ} (ha : 1 ≤ a) (c : ℕ → ℕ) {j : ℕ}
    (hj : j ∈ ((Finset.Ico a b).sum fun i ↦ Finsupp.single (i - 1) (c i)).support) :
    a - 1 ≤ j ∧ j + 1 < b := by
  rw [Finsupp.mem_support_iff, finset_Ico_sum_single_apply ha] at hj
  split_ifs at hj with h
  · omega
  · exact absurd rfl hj

private lemma finDegSum_congr {c₁ c₂ : ℕ → ℕ} {n : ℕ} (h : ∀ i ≤ n, c₁ i = c₂ i) :
    finDegSum.{u} c₁ n = finDegSum.{u} c₂ n := by
  induction n with
  | zero => simp [h 0 le_rfl]
  | succ k ih =>
    rw [finDegSum_succ, finDegSum_succ, h (k + 1) le_rfl,
      ih (fun i hi ↦ h i (Nat.le_succ_of_le hi))]

private lemma cnfEvalFin_finset_Ico_single {a b : ℕ} (ha : 1 ≤ a) (c : ℕ → ℕ) :
    cnfEvalFin.{u} ((Finset.Ico a b).sum fun i ↦ Finsupp.single (i - 1) (c i)) =
      (((List.range b).drop a).reverse.map fun i ↦
        lexMul (c i : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ (i - 1))).sum := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hico : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hadd : Finsupp.single (b - 1) (c b) +
          ((Finset.Ico a b).sum fun i ↦ Finsupp.single (i - 1) (c i)) =
          cnfAdd (Finsupp.single (b - 1) (c b))
            ((Finset.Ico a b).sum fun i ↦ Finsupp.single (i - 1) (c i)) := by
        refine (cnfAdd_eq_add_of_support_le fun x hx y hy ↦ ?_).symm
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
        have hy' := (support_finset_Ico_sum_single ha c hy).2; omega
      rw [hico, Finset.sum_insert (by simp), hadd, cnfEvalFin_cnfAdd, cnfEvalFin_single, ih,
        List.range_succ, List.drop_append_of_le_length (by simpa using hab), List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons, List.sum_cons]
    · have heq : Finset.Ico a (b + 1) = ∅ := by
        ext i; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      have hdrop : (List.range (b + 1)).drop a = [] := List.drop_of_length_le (by simp; omega)
      simp [heq, hdrop]

private lemma cnfEvalFin_finset_Ico_one (m : ℕ) (hm : 2 ≤ m) (c : ℕ → ℕ) :
    cnfEvalFin.{u} ((Finset.Ico 1 m).sum fun i ↦ Finsupp.single (i - 1) (c i)) =
      finDegSum (fun i ↦ c (i + 1)) (m - 2) := by
  rw [cnfEvalFin_eq_finDegSum _ (m := m - 2) (fun j hj ↦ by
    have := (support_finset_Ico_sum_single le_rfl c hj).2; omega)]
  refine finDegSum_congr fun j hj ↦ ?_
  rw [finset_Ico_sum_single_apply le_rfl, ite_true_of ⟨by omega, by omega⟩]

private lemma bsd_apply_of_isLimitCNF {f : FiniteDegCNF} (hf : f 0 = 0) (j : ℕ) :
    bsd f j = f (j + 1) := by cases j <;> simp [hf]

private lemma bsd_linear_apply {f g : FiniteDegCNF}
    (hf : IsPosLimitCNF f) (hg : IsPosLimitCNF g) (hfdeg : 2 ≤ cnfDeg f) (hgdeg : 2 ≤ cnfDeg g)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (i : ℕ) :
    bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) i =
      if cnfDeg g - 1 < i then
        if i = cnfDeg f - 1 then p * f (i + 1) else f (i + 1)
      else if i = cnfDeg g - 1 then
        (if i = cnfDeg f - 1 then p * f (i + 1) else f (i + 1)) + q * g (i + 1)
      else g (i + 1) := by
  rw [bsd_linear_of_isPosLimitCNF_of_two_le_deg hf hfdeg hgdeg hp hq, cnfAdd_apply,
    cnfDeg_cnfSMul hq, cnfDeg_bsd, cnfSMul_apply hp, cnfSMul_apply hq, cnfDeg_bsd, cnfDeg_bsd,
    bsd_apply_of_isLimitCNF (isPosLimitCNF_iff.mp hf).2,
    bsd_apply_of_isLimitCNF (isPosLimitCNF_iff.mp hg).2]
  rcases lt_trichotomy i (cnfDeg g - 1) with hlt | heq | hgt
  · simp [hlt.not_gt, hlt.ne]
  · simp [heq]
  · simp [hgt]

/-- Explicit Case (1) (`deg f < deg g`) of
`\label{bsd is linear on limit ordinals of finite degree at least 2}` on `FiniteDegCNF`. -/
theorem bsd_linear_cnf_of_lt {f g : FiniteDegCNF}
    (hf : IsPosLimitCNF f) (hg : IsPosLimitCNF g) (hfdeg : 2 ≤ cnfDeg f) (hgdeg : 2 ≤ cnfDeg g)
    (hlt : cnfDeg f < cnfDeg g) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) =
      Finsupp.single (cnfDeg g - 1) (q * g (cnfDeg g)) +
        ((Finset.Ico 1 (cnfDeg g)).sum fun i ↦ Finsupp.single (i - 1) (g i)) ∧
    ∀ i : ℕ, bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) i =
      if i = cnfDeg g - 1 then q * g (cnfDeg g)
      else if i < cnfDeg g - 1 then g (i + 1) else 0 := by
  have hcoeff : ∀ i : ℕ, bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) i =
      if i = cnfDeg g - 1 then q * g (cnfDeg g)
      else if i < cnfDeg g - 1 then g (i + 1) else 0 := fun i ↦ by
    rw [bsd_linear_apply hf hg hfdeg hgdeg hp hq]
    rcases lt_trichotomy i (cnfDeg g - 1) with hi | hi | hi
    · rw [ite_false_of hi.not_gt, ite_false_of hi.ne, ite_false_of hi.ne, ite_true_of hi]
    · rw [ite_false_of (by omega), ite_true_of hi, ite_false_of (by omega),
        apply_eq_zero_of_cnfDeg_lt (by omega : cnfDeg f < i + 1), zero_add,
        ite_true_of hi, show i + 1 = cnfDeg g by omega]
    · rw [ite_true_of hi, ite_false_of (by omega),
        apply_eq_zero_of_cnfDeg_lt (by omega : cnfDeg f < i + 1), ite_false_of hi.ne',
        ite_false_of hi.not_gt]
  refine ⟨?_, hcoeff⟩
  ext i; rw [hcoeff i, Finsupp.add_apply, Finsupp.single_apply,
    finset_Ico_sum_single_apply le_rfl]
  rcases lt_trichotomy i (cnfDeg g - 1) with hi | hi | hi
  · rw [ite_false_of hi.ne, ite_true_of hi, ite_false_of hi.ne',
      ite_true_of ⟨by omega, by omega⟩, zero_add]
  · rw [ite_true_of hi, ite_true_of hi.symm, ite_false_of (by omega), add_zero]
  · rw [ite_false_of hi.ne', ite_false_of hi.not_gt, ite_false_of hi.ne, ite_false_of (by omega),
      add_zero]

private lemma single_add_ico_eq_cnfAdd (m c : ℕ) (g : FiniteDegCNF) :
    Finsupp.single (m - 1) c + ((Finset.Ico 1 m).sum fun i ↦ Finsupp.single (i - 1) (g i)) =
      cnfAdd (Finsupp.single (m - 1) c)
        ((Finset.Ico 1 m).sum fun i ↦ Finsupp.single (i - 1) (g i)) :=
  (cnfAdd_eq_add_of_support_le fun x hx y hy ↦ by
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
    have hy' := (support_finset_Ico_sum_single le_rfl g hy).2; omega).symm

/-- Explicit Case (1) (`finOrdDeg α < finOrdDeg β`) of
`\label{bsd is linear on limit ordinals of finite degree at least 2}` on `Ordinal`. -/
theorem condenseOrd_linear_of_lt {α β : Ordinal.{u}}
    (hαlim : Order.IsSuccLimit α) (hαfin : HasFiniteDeg α)
    (hβlim : Order.IsSuccLimit β) (hβfin : HasFiniteDeg β)
    (hαdeg : 2 ≤ finOrdDeg α) (hβdeg : 2 ≤ finOrdDeg β)
    (hlt : finOrdDeg α < finOrdDeg β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    condenseOrd (lexMul (p : Ordinal.{u}) α + lexMul (q : Ordinal.{u}) β) =
      lexMul ((q * Ordinal.cnfCoeff β (finOrdDeg β : Ordinal.{u}) : ℕ) : Ordinal.{u})
        ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg β - 1)) +
        finDegSum (fun i ↦ Ordinal.cnfCoeff β (i + 1 : ℕ)) (finOrdDeg β - 2) := by
  let f := phi ⟨α, hαfin⟩; let g := phi ⟨β, hβfin⟩
  have hf_deg : cnfDeg f = finOrdDeg α := cnfDeg_phi ⟨α, hαfin⟩
  have hg_deg : cnfDeg g = finOrdDeg β := cnfDeg_phi ⟨β, hβfin⟩
  have h1 := (bsd_linear_cnf_of_lt ((isPosLimitCNF_phi_iff ⟨α, hαfin⟩).mpr hαlim)
    ((isPosLimitCNF_phi_iff ⟨β, hβfin⟩).mpr hβlim) (hf_deg ▸ hαdeg) (hg_deg ▸ hβdeg)
    (by rw [hf_deg, hg_deg]; exact hlt) hp hq).1
  rw [single_add_ico_eq_cnfAdd] at h1; have hord := congrArg cnfEvalFin.{u} h1
  rw [cnfEvalFin_bsd, cnfEvalFin_cnfAdd, cnfEvalFin_cnfSMul, cnfEvalFin_cnfSMul,
    cnfEvalFin_phi, cnfEvalFin_phi, cnfEvalFin_cnfAdd, cnfEvalFin_single,
    cnfEvalFin_finset_Ico_one (cnfDeg g) (hg_deg ▸ hβdeg), hg_deg] at hord
  rw [hord]; congr 1
  · congr 1; simp [phi_apply]
  · exact finDegSum_congr fun i _ ↦ phi_apply ⟨β, hβfin⟩ (i + 1)

/-- Explicit Case (2) (`deg f = deg g`) of
`\label{bsd is linear on limit ordinals of finite degree at least 2}` on `FiniteDegCNF`. -/
theorem bsd_linear_cnf_of_eq {f g : FiniteDegCNF}
    (hf : IsPosLimitCNF f) (hg : IsPosLimitCNF g) (hfdeg : 2 ≤ cnfDeg f) (hgdeg : 2 ≤ cnfDeg g)
    (heq : cnfDeg f = cnfDeg g) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) =
      Finsupp.single (cnfDeg f - 1) (p * f (cnfDeg f) + q * g (cnfDeg f)) +
        ((Finset.Ico 1 (cnfDeg f)).sum fun i ↦ Finsupp.single (i - 1) (g i)) ∧
    ∀ i : ℕ, bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) i =
      if i = cnfDeg f - 1 then p * f (cnfDeg f) + q * g (cnfDeg f)
      else if i < cnfDeg f - 1 then g (i + 1) else 0 := by
  have hcoeff : ∀ i : ℕ, bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) i =
      if i = cnfDeg f - 1 then p * f (cnfDeg f) + q * g (cnfDeg f)
      else if i < cnfDeg f - 1 then g (i + 1) else 0 := fun i ↦ by
    rw [bsd_linear_apply hf hg hfdeg hgdeg hp hq, ← heq]
    rcases lt_trichotomy i (cnfDeg f - 1) with hi | hi | hi
    · rw [ite_false_of hi.not_gt, ite_false_of hi.ne, ite_false_of hi.ne, ite_true_of hi]
    · rw [ite_false_of (by omega), ite_true_of hi, ite_true_of hi, ite_true_of hi,
        show i + 1 = cnfDeg f by omega]
    · rw [ite_true_of hi, ite_false_of hi.ne', ite_false_of hi.ne', ite_false_of hi.not_gt,
        apply_eq_zero_of_cnfDeg_lt (by omega : cnfDeg f < i + 1)]
  refine ⟨?_, hcoeff⟩
  ext i; rw [hcoeff i, Finsupp.add_apply, Finsupp.single_apply,
    finset_Ico_sum_single_apply le_rfl]
  rcases lt_trichotomy i (cnfDeg f - 1) with hi | hi | hi
  · rw [ite_false_of hi.ne, ite_true_of hi, ite_false_of hi.ne',
      ite_true_of ⟨by omega, by omega⟩, zero_add]
  · rw [ite_true_of hi, ite_true_of hi.symm, ite_false_of (by omega), add_zero]
  · rw [ite_false_of hi.ne', ite_false_of hi.not_gt, ite_false_of hi.ne, ite_false_of (by omega),
      add_zero]

/-- Explicit Case (2) (`finOrdDeg α = finOrdDeg β`) of
`\label{bsd is linear on limit ordinals of finite degree at least 2}` on `Ordinal`. -/
theorem condenseOrd_linear_of_eq {α β : Ordinal.{u}}
    (hαlim : Order.IsSuccLimit α) (hαfin : HasFiniteDeg α)
    (hβlim : Order.IsSuccLimit β) (hβfin : HasFiniteDeg β)
    (hαdeg : 2 ≤ finOrdDeg α) (hβdeg : 2 ≤ finOrdDeg β)
    (heq : finOrdDeg α = finOrdDeg β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    condenseOrd (lexMul (p : Ordinal.{u}) α + lexMul (q : Ordinal.{u}) β) =
      lexMul (((p * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) +
          q * Ordinal.cnfCoeff β (finOrdDeg α : Ordinal.{u}) : ℕ)) : Ordinal.{u})
        ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg α - 1)) +
        finDegSum (fun i ↦ Ordinal.cnfCoeff β (i + 1 : ℕ)) (finOrdDeg α - 2) := by
  let f := phi ⟨α, hαfin⟩; let g := phi ⟨β, hβfin⟩
  have hf_deg : cnfDeg f = finOrdDeg α := cnfDeg_phi ⟨α, hαfin⟩
  have hg_deg : cnfDeg g = finOrdDeg β := cnfDeg_phi ⟨β, hβfin⟩
  have h1 := (bsd_linear_cnf_of_eq ((isPosLimitCNF_phi_iff ⟨α, hαfin⟩).mpr hαlim)
    ((isPosLimitCNF_phi_iff ⟨β, hβfin⟩).mpr hβlim) (hf_deg ▸ hαdeg) (hg_deg ▸ hβdeg)
    (by rw [hf_deg, hg_deg]; exact heq) hp hq).1
  rw [single_add_ico_eq_cnfAdd] at h1; have hord := congrArg cnfEvalFin.{u} h1
  rw [cnfEvalFin_bsd, cnfEvalFin_cnfAdd, cnfEvalFin_cnfSMul, cnfEvalFin_cnfSMul,
    cnfEvalFin_phi, cnfEvalFin_phi, cnfEvalFin_cnfAdd, cnfEvalFin_single,
    cnfEvalFin_finset_Ico_one (cnfDeg f) (hf_deg ▸ hαdeg), hf_deg] at hord
  rw [hord]; congr 1
  · congr 1; simp [phi_apply]
  · exact finDegSum_congr fun i _ ↦ phi_apply ⟨β, hβfin⟩ (i + 1)

/-- Explicit Case (3) (`deg g < deg f`) of
`\label{bsd is linear on limit ordinals of finite degree at least 2}` on `FiniteDegCNF`. -/
theorem bsd_linear_cnf_of_gt {f g : FiniteDegCNF}
    (hf : IsPosLimitCNF f) (hg : IsPosLimitCNF g) (hfdeg : 2 ≤ cnfDeg f) (hgdeg : 2 ≤ cnfDeg g)
    (hgt : cnfDeg g < cnfDeg f) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) =
      Finsupp.single (cnfDeg f - 1) (p * f (cnfDeg f)) +
        ((Finset.Ico (cnfDeg g + 1) (cnfDeg f)).sum fun i ↦ Finsupp.single (i - 1) (f i)) +
        Finsupp.single (cnfDeg g - 1) (f (cnfDeg g) + q * g (cnfDeg g)) +
        ((Finset.Ico 1 (cnfDeg g)).sum fun i ↦ Finsupp.single (i - 1) (g i)) ∧
    ∀ i : ℕ, bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) i =
      if i = cnfDeg f - 1 then p * f (cnfDeg f)
      else if cnfDeg g - 1 < i ∧ i < cnfDeg f - 1 then f (i + 1)
      else if i = cnfDeg g - 1 then f (cnfDeg g) + q * g (cnfDeg g)
      else if i < cnfDeg g - 1 then g (i + 1) else 0 := by
  have hcoeff : ∀ i : ℕ, bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) i =
      if i = cnfDeg f - 1 then p * f (cnfDeg f)
      else if cnfDeg g - 1 < i ∧ i < cnfDeg f - 1 then f (i + 1)
      else if i = cnfDeg g - 1 then f (cnfDeg g) + q * g (cnfDeg g)
      else if i < cnfDeg g - 1 then g (i + 1) else 0 := fun i ↦ by
    rw [bsd_linear_apply hf hg hfdeg hgdeg hp hq]
    rcases lt_trichotomy i (cnfDeg g - 1) with him | him | hmi
    · rw [ite_false_of him.not_gt, ite_false_of him.ne, ite_false_of (by omega),
        ite_false_of (by omega), ite_false_of him.ne, ite_true_of him]
    · rw [ite_false_of him.not_gt, ite_true_of him, ite_false_of (by omega),
        ite_false_of (by omega), ite_false_of (by omega), ite_true_of him,
        show i + 1 = cnfDeg g by omega]
    · rcases lt_trichotomy i (cnfDeg f - 1) with hin | hin | hni
      · rw [ite_true_of hmi, ite_false_of hin.ne, ite_false_of hin.ne, ite_true_of ⟨hmi, hin⟩]
      · rw [ite_true_of hmi, ite_true_of hin, ite_true_of hin, show i + 1 = cnfDeg f by omega]
      · rw [ite_true_of hmi, ite_false_of hni.ne', ite_false_of hni.ne', ite_false_of (by omega),
          ite_false_of hmi.ne', ite_false_of (by omega),
          apply_eq_zero_of_cnfDeg_lt (by omega : cnfDeg f < i + 1)]
  refine ⟨?_, hcoeff⟩
  ext i; rw [hcoeff i]; simp only [Finsupp.add_apply, Finsupp.single_apply,
    finset_Ico_sum_single_apply le_rfl, finset_Ico_sum_single_apply (by omega : 1 ≤ cnfDeg g + 1)]
  rcases lt_trichotomy i (cnfDeg g - 1) with him | him | hmi
  · rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of him.ne, ite_true_of him,
      ite_false_of (by omega), ite_false_of (by omega), ite_false_of him.ne',
      ite_true_of ⟨by omega, by omega⟩]; omega
  · rw [ite_false_of (by omega), ite_false_of (by omega), ite_true_of him,
      ite_false_of (by omega), ite_false_of (by omega), ite_true_of him.symm,
      ite_false_of (by omega)]; omega
  · rcases lt_trichotomy i (cnfDeg f - 1) with hin | hin | hni
    · rw [ite_false_of hin.ne, ite_true_of ⟨hmi, hin⟩, ite_false_of hin.ne',
        ite_true_of ⟨by omega, by omega⟩, ite_false_of hmi.ne, ite_false_of (by omega)]; omega
    · rw [ite_true_of hin, ite_true_of hin.symm, ite_false_of (by omega),
        ite_false_of hmi.ne, ite_false_of (by omega)]; omega
    · rw [ite_false_of hni.ne', ite_false_of (by omega), ite_false_of hmi.ne',
        ite_false_of (by omega), ite_false_of hni.ne, ite_false_of (by omega),
        ite_false_of hmi.ne, ite_false_of (by omega)]; simp

/-- Explicit Case (3) (`finOrdDeg β < finOrdDeg α`) of
`\label{bsd is linear on limit ordinals of finite degree at least 2}` on `Ordinal`, handling both
`n = m + 1` and `n ≥ m + 2` uniformly. -/
theorem condenseOrd_linear_of_gt {α β : Ordinal.{u}}
    (hαlim : Order.IsSuccLimit α) (hαfin : HasFiniteDeg α)
    (hβlim : Order.IsSuccLimit β) (hβfin : HasFiniteDeg β)
    (hαdeg : 2 ≤ finOrdDeg α) (hβdeg : 2 ≤ finOrdDeg β)
    (hgt : finOrdDeg β < finOrdDeg α) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    condenseOrd (lexMul (p : Ordinal.{u}) α + lexMul (q : Ordinal.{u}) β) =
      lexMul ((p * Ordinal.cnfCoeff α (finOrdDeg α : Ordinal.{u}) : ℕ) : Ordinal.{u})
        ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg α - 1)) +
        (((List.range (finOrdDeg α)).drop (finOrdDeg β + 1)).reverse.map fun i : ℕ ↦
          lexMul (Ordinal.cnfCoeff α (i : Ordinal.{u}) : Ordinal.{u})
            ((Ordinal.omega0 : Ordinal.{u}) ^ (i - 1))).sum +
        lexMul ((Ordinal.cnfCoeff α (finOrdDeg β : Ordinal.{u}) +
            q * Ordinal.cnfCoeff β (finOrdDeg β : Ordinal.{u}) : ℕ) : Ordinal.{u})
          ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg β - 1)) +
        finDegSum (fun i ↦ Ordinal.cnfCoeff β (i + 1 : ℕ)) (finOrdDeg β - 2) := by
  let f := phi ⟨α, hαfin⟩; let g := phi ⟨β, hβfin⟩
  have hf_deg : cnfDeg f = finOrdDeg α := cnfDeg_phi ⟨α, hαfin⟩
  have hg_deg : cnfDeg g = finOrdDeg β := cnfDeg_phi ⟨β, hβfin⟩
  have h1 := (bsd_linear_cnf_of_gt ((isPosLimitCNF_phi_iff ⟨α, hαfin⟩).mpr hαlim)
    ((isPosLimitCNF_phi_iff ⟨β, hβfin⟩).mpr hβlim) (hf_deg ▸ hαdeg) (hg_deg ▸ hβdeg)
    (by rw [hf_deg, hg_deg]; exact hgt) hp hq).1
  let B1 := Finsupp.single (cnfDeg f - 1) (p * f (cnfDeg f))
  let B2 := (Finset.Ico (cnfDeg g + 1) (cnfDeg f)).sum fun i ↦ Finsupp.single (i - 1) (f i)
  let B3 := Finsupp.single (cnfDeg g - 1) (f (cnfDeg g) + q * g (cnfDeg g))
  let B4 := (Finset.Ico 1 (cnfDeg g)).sum fun i ↦ Finsupp.single (i - 1) (g i)
  have h34 : B3 + B4 = cnfAdd B3 B4 := single_add_ico_eq_cnfAdd (cnfDeg g) _ g
  have h234 : B2 + (B3 + B4) = cnfAdd B2 (cnfAdd B3 B4) := by
    rw [h34]; refine (cnfAdd_eq_add_of_support_le fun x hx y hy ↦ ?_).symm
    have hx' := (support_finset_Ico_sum_single (by omega) f hx).1
    rw [← h34] at hy; rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy1 | hy2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy1)]; omega
    · have hy2' := (support_finset_Ico_sum_single le_rfl g hy2).2; omega
  have h1234 : B1 + B2 + B3 + B4 = cnfAdd B1 (cnfAdd B2 (cnfAdd B3 B4)) := by
    rw [add_assoc B1, add_assoc B1, add_assoc B2, h234]
    refine (cnfAdd_eq_add_of_support_le fun x hx y hy ↦ ?_).symm
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
    rw [← h234] at hy; rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy2 | hy34
    · have := (support_finset_Ico_sum_single (by omega) f hy2).2; omega
    · rcases Finset.mem_union.mp (Finsupp.support_add hy34) with hy3 | hy4
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy3)]; omega
      · have := (support_finset_Ico_sum_single le_rfl g hy4).2; omega
  change bsd (cnfAdd (cnfSMul p f) (cnfSMul q g)) = B1 + B2 + B3 + B4 at h1
  rw [h1234] at h1; have hord := congrArg cnfEvalFin.{u} h1
  rw [cnfEvalFin_bsd, cnfEvalFin_cnfAdd, cnfEvalFin_cnfSMul, cnfEvalFin_cnfSMul,
    cnfEvalFin_phi, cnfEvalFin_phi, cnfEvalFin_cnfAdd, cnfEvalFin_cnfAdd,
    cnfEvalFin_cnfAdd] at hord
  rw [hord, ← add_assoc, ← add_assoc]; congr 1
  · congr 1
    · congr 1
      · dsimp only [B1]; rw [cnfEvalFin_single, hf_deg]; dsimp only [f]; rw [phi_apply]
      · rw [show cnfEvalFin.{u} B2 = _ from
          cnfEvalFin_finset_Ico_single (by omega : 1 ≤ cnfDeg g + 1) f, hf_deg, hg_deg]
        congr 1; exact List.map_congr_left fun i _ ↦ by rw [phi_apply]
    · dsimp only [B3]; rw [hg_deg, cnfEvalFin_single]; dsimp only [f, g]; rw [phi_apply, phi_apply]
  · rw [cnfEvalFin_finset_Ico_one (cnfDeg g) (hg_deg ▸ hβdeg), hg_deg]
    exact finDegSum_congr fun i _ ↦ phi_apply ⟨β, hβfin⟩ (i + 1)

end LinearityOnDegTwoLimits

section GeneralQuasiLinearity

/-- Every positive limit CNF has degree at least `1`. -/
theorem one_le_cnfDeg_of_isPosLimitCNF {f : FiniteDegCNF} (hf : IsPosLimitCNF f) :
    1 ≤ cnfDeg f := by
  by_contra hlt; obtain ⟨hne, hf0⟩ := isPosLimitCNF_iff.mp hf
  apply hne; ext i; cases i with
  | zero => exact hf0
  | succ k => exact apply_eq_zero_of_cnfDeg_lt (by omega)

/-- Every finite-degree limit ordinal has `finOrdDeg` at least `1`. -/
theorem one_le_finOrdDeg_of_isSuccLimit {α : Ordinal.{u}} (hlim : Order.IsSuccLimit α)
    (hα : HasFiniteDeg α) : 1 ≤ finOrdDeg α := by
  rw [← cnfDeg_phi ⟨α, hα⟩]
  exact one_le_cnfDeg_of_isPosLimitCNF ((isPosLimitCNF_phi_iff ⟨α, hα⟩).mpr hlim)

/-- General quasi-linearity Eq (1) (`\label{lol}`, L954–958) on `List (ℕ × FiniteDegCNF)`
(using repaired exponent `cnfDeg x.2 - 1` in place of source typo `\deg(a_i) - 1`). -/
theorem bsd_linear_comb_list_eq_one (l : List (ℕ × FiniteDegCNF))
    (hl : ∀ x ∈ l, 0 < x.1 ∧ IsPosLimitCNF x.2) :
    bsd (cnfListAdd (l.map fun x ↦ cnfSMul x.1 x.2)) =
      cnfListAdd (l.map fun x ↦
        cnfAdd (Finsupp.single (cnfDeg x.2 - 1) ((x.1 - 1) * x.2 (cnfDeg x.2))) (bsd x.2)) := by
  rw [bsd_cnfListAdd_of_isLimitCNF (fun g hg ↦ by
    rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩; have hx' := hl x hx
    exact (isLimitCNF_cnfSMul_iff hx'.1).mpr (isLimitCNF_iff.mpr (isPosLimitCNF_iff.mp hx'.2).2)),
    List.map_map]
  congr 1; refine List.map_congr_left fun x hx ↦ ?_
  exact bsd_cnfSMul_eq_cnfAdd_single (one_le_cnfDeg_of_isPosLimitCNF (hl x hx).2) (hl x hx).1

/-- General quasi-linearity Eq (2) (`\label{lol}`, L959–962) on `List (ℕ × FiniteDegCNF)` when
each summand has degree at least `2`. -/
theorem bsd_linear_comb_list_eq_two (l : List (ℕ × FiniteDegCNF))
    (hl : ∀ x ∈ l, 0 < x.1 ∧ IsPosLimitCNF x.2 ∧ 2 ≤ cnfDeg x.2) :
    bsd (cnfListAdd (l.map fun x ↦ cnfSMul x.1 x.2)) =
      cnfListAdd (l.map fun x ↦
        cnfAdd (Finsupp.single (cnfDeg x.2 - 1) ((x.1 - 1) * x.2 (cnfDeg x.2))) (bsd x.2)) ∧
    cnfListAdd (l.map fun x ↦
        cnfAdd (Finsupp.single (cnfDeg x.2 - 1) ((x.1 - 1) * x.2 (cnfDeg x.2))) (bsd x.2)) =
      cnfListAdd (l.map fun x ↦ cnfSMul x.1 (bsd x.2)) := by
  refine ⟨bsd_linear_comb_list_eq_one l (fun x hx ↦ ⟨(hl x hx).1, (hl x hx).2.1⟩), ?_⟩
  congr 1; refine List.map_congr_left fun x hx ↦ ?_
  exact (bsd_cnfSMul_of_two_le_deg (hl x hx).2.2 (hl x hx).1).2.symm

/-- `Fin s`-indexed CNF Eq (1) of `\label{lol}` (generalized to any `s : ℕ`). -/
theorem bsd_linear_comb_fin_eq_one {s : ℕ} (p : Fin s → ℕ) (f : Fin s → FiniteDegCNF)
    (hp : ∀ i, 0 < p i) (hf : ∀ i, IsPosLimitCNF (f i)) :
    bsd (cnfListAdd (List.ofFn fun i ↦ cnfSMul (p i) (f i))) =
      cnfListAdd (List.ofFn fun i ↦
        cnfAdd (Finsupp.single (cnfDeg (f i) - 1) ((p i - 1) * f i (cnfDeg (f i))))
          (bsd (f i))) := by
  let l := List.ofFn fun i : Fin s ↦ (p i, f i)
  have h := bsd_linear_comb_list_eq_one l fun x hx ↦ by
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact ⟨hp i, hf i⟩
  simpa [l, Function.comp_def, List.map_ofFn] using h

/-- `Fin s`-indexed CNF Eq (2) of `\label{lol}` (`∀ i, 2 ≤ cnfDeg (f i)`, any `s : ℕ`). -/
theorem bsd_linear_comb_fin_eq_two {s : ℕ} (p : Fin s → ℕ) (f : Fin s → FiniteDegCNF)
    (hp : ∀ i, 0 < p i) (hf : ∀ i, IsPosLimitCNF (f i)) (hfdeg : ∀ i, 2 ≤ cnfDeg (f i)) :
    bsd (cnfListAdd (List.ofFn fun i ↦ cnfSMul (p i) (f i))) =
      cnfListAdd (List.ofFn fun i ↦
        cnfAdd (Finsupp.single (cnfDeg (f i) - 1) ((p i - 1) * f i (cnfDeg (f i))))
          (bsd (f i))) ∧
    cnfListAdd (List.ofFn fun i ↦
        cnfAdd (Finsupp.single (cnfDeg (f i) - 1) ((p i - 1) * f i (cnfDeg (f i))))
          (bsd (f i))) =
      cnfListAdd (List.ofFn fun i ↦ cnfSMul (p i) (bsd (f i))) := by
  let l := List.ofFn fun i : Fin s ↦ (p i, f i)
  have h := bsd_linear_comb_list_eq_two l fun x hx ↦ by
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact ⟨hp i, hf i, hfdeg i⟩
  simpa [l, Function.comp_def, List.map_ofFn] using h

/-- Ordinal Eq (1) of `\label{lol}` (any `s : ℕ`): `condenseOrd` of `∑ p_i α_i` equals
`∑ ((p_i - 1) a_{n_i} ω^{n_i - 1} + condenseOrd α_i)`. -/
theorem condenseOrd_linear_comb_fin_eq_one {s : ℕ} (p : Fin s → ℕ)
    (α : Fin s → Ordinal.{u}) (hp : ∀ i, 0 < p i)
    (hα : ∀ i, Order.IsSuccLimit (α i) ∧ HasFiniteDeg (α i)) :
    condenseOrd (List.ofFn fun i ↦ lexMul (p i : Ordinal.{u}) (α i)).sum =
      (List.ofFn fun i ↦ lexMul (((p i - 1) *
          Ordinal.cnfCoeff (α i) (finOrdDeg (α i) : Ordinal.{u}) : ℕ) : Ordinal.{u})
          ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg (α i) - 1)) + condenseOrd (α i)).sum := by
  let f : Fin s → FiniteDegCNF := fun i ↦ phi ⟨α i, (hα i).2⟩
  have h := congrArg cnfEvalFin.{u} (bsd_linear_comb_fin_eq_one p f hp fun i ↦
    (isPosLimitCNF_phi_iff ⟨α i, (hα i).2⟩).mpr (hα i).1)
  rw [cnfEvalFin_bsd_cnfListAdd, cnfEvalFin_cnfListAdd] at h
  simp only [List.map_ofFn, Function.comp_def, cnfEvalFin_cnfSMul, cnfEvalFin_cnfAdd,
    cnfEvalFin_single, cnfEvalFin_bsd, f, cnfEvalFin_phi, cnfDeg_phi, phi_apply] at h
  exact h

/-- Ordinal Eq (2) of `\label{lol}` (`∀ i, 2 ≤ finOrdDeg (α i)`, any `s : ℕ`): both equal
`∑ p_i (condenseOrd α_i)`. -/
theorem condenseOrd_linear_comb_fin_eq_two {s : ℕ} (p : Fin s → ℕ)
    (α : Fin s → Ordinal.{u}) (hp : ∀ i, 0 < p i)
    (hα : ∀ i, Order.IsSuccLimit (α i) ∧ HasFiniteDeg (α i))
    (hdeg : ∀ i, 2 ≤ finOrdDeg (α i)) :
    condenseOrd (List.ofFn fun i ↦ lexMul (p i : Ordinal.{u}) (α i)).sum =
      (List.ofFn fun i ↦ lexMul (((p i - 1) *
          Ordinal.cnfCoeff (α i) (finOrdDeg (α i) : Ordinal.{u}) : ℕ) : Ordinal.{u})
          ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg (α i) - 1)) + condenseOrd (α i)).sum ∧
    (List.ofFn fun i ↦ lexMul (((p i - 1) *
          Ordinal.cnfCoeff (α i) (finOrdDeg (α i) : Ordinal.{u}) : ℕ) : Ordinal.{u})
          ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg (α i) - 1)) + condenseOrd (α i)).sum =
      (List.ofFn fun i ↦ lexMul (p i : Ordinal.{u}) (condenseOrd (α i))).sum := by
  let f : Fin s → FiniteDegCNF := fun i ↦ phi ⟨α i, (hα i).2⟩
  have h := bsd_linear_comb_fin_eq_two p f hp
    (fun i ↦ (isPosLimitCNF_phi_iff ⟨α i, (hα i).2⟩).mpr (hα i).1)
    (fun i ↦ by simpa [f] using hdeg i)
  have h2 := congrArg cnfEvalFin.{u} h.2
  rw [cnfEvalFin_cnfListAdd, cnfEvalFin_cnfListAdd] at h2
  simp only [List.map_ofFn, Function.comp_def, cnfEvalFin_cnfAdd, cnfEvalFin_single,
    cnfEvalFin_bsd, cnfEvalFin_cnfSMul, f, cnfEvalFin_phi, cnfDeg_phi, phi_apply] at h2
  exact ⟨condenseOrd_linear_comb_fin_eq_one p α hp hα, h2⟩

/-- Counterexample for the typo `\deg(a_i) - 1` in `\label{lol}` (L957, L961, L968): for
`s = 2`, `p₁ = p₂ = 2`, `α₁ = α₂ = ω ^ 2`, `\deg(a_i) - 1 = 0` yields `2 ω ≠ 4 ω`. -/
theorem erratum_lol_literal_deg_coeff :
    condenseOrd (lexMul (2 : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ 2) +
        lexMul (2 : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ 2)) ≠
      (lexMul (1 : Ordinal.{u})
            ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg (1 : Ordinal.{u}) - 1)) +
          condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ 2)) +
        (lexMul (1 : Ordinal.{u})
              ((Ordinal.omega0 : Ordinal.{u}) ^ (finOrdDeg (1 : Ordinal.{u}) - 1)) +
            condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ 2)) := by
  have hc2 : condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ 2) = Ordinal.omega0 := by
    rw [← Ordinal.opow_natCast, Nat.cast_ofNat, condenseOrd_omega0_sq]
  have hdeg1 : finOrdDeg (1 : Ordinal.{u}) = 0 := by
    rw [← Nat.cast_one (R := Ordinal.{u}), finOrdDeg_natCast]
  have hl : condenseOrd (lexMul (2 : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ 2) +
      lexMul (2 : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ 2)) =
      lexMul ((4 : ℕ) : Ordinal.{u}) Ordinal.omega0 := by
    have h2 : lexMul (2 : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ 2) +
        lexMul (2 : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ 2) =
        lexMul ((4 : ℕ) : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ 2) := by
      rw [← add_lexMul, ← Nat.cast_ofNat (n := 2), ← Nat.cast_add]
    rw [h2, show (2 : ℕ) = 1 + 1 from rfl, condenseOrd_lexMul_natCast_omega0_pow_succ 4 1,
      pow_one]
  rw [hl, hc2, hdeg1, Nat.zero_sub, pow_zero, lexMul_one_left,
    Ordinal.one_add_omega0, ← lexMul_two_left, ← Nat.cast_ofNat (n := 2), lexMul_def, lexMul_def]
  intro heq
  have hc4 :
      Ordinal.cnfCoeff ((Ordinal.omega0 : Ordinal.{u}) * ((4 : ℕ) : Ordinal.{u})) 1 = 4 := by
    rw [← Ordinal.opow_one (Ordinal.omega0 : Ordinal.{u}),
      Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.single_eq_same]
  have hc2' :
      Ordinal.cnfCoeff ((Ordinal.omega0 : Ordinal.{u}) * ((2 : ℕ) : Ordinal.{u})) 1 = 2 := by
    rw [← Ordinal.opow_one (Ordinal.omega0 : Ordinal.{u}),
      Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.single_eq_same]
  have hcoeff := congrArg (fun x ↦ Ordinal.cnfCoeff x 1) heq
  rw [hc4, hc2'] at hcoeff; omega

private lemma cnfEvalFin_single_add_single_of_gt {m n a b : ℕ} (h : n < m) :
    cnfEvalFin.{u} (Finsupp.single m a + Finsupp.single n b) =
      lexMul (a : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ m) +
        lexMul (b : Ordinal.{u}) ((Ordinal.omega0 : Ordinal.{u}) ^ n) := by
  have hadd : Finsupp.single m a + Finsupp.single n b =
      cnfAdd (Finsupp.single m a) (Finsupp.single n b) :=
    (cnfAdd_eq_add_of_support_le fun x hx y hy ↦ by
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx),
        Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]; omega).symm
  rw [hadd, cnfEvalFin_cnfAdd, cnfEvalFin_single, cnfEvalFin_single]

/-- Remark L973 witness: `ω ^ 2 + ω` is a limit ordinal of degree `2`, whereas
`bsd (ω ^ 2 + ω) = ω + 1` is a successor ordinal of degree `1` (`¬ IsLimitCNF` and
`¬ Order.IsSuccLimit`). -/
theorem bsd_omega0_sq_add_omega0_not_limit :
    let f : FiniteDegCNF := Finsupp.single 2 1 + Finsupp.single 1 1
    IsPosLimitCNF f ∧ cnfDeg f = 2 ∧
      bsd f = Finsupp.single 1 1 + Finsupp.single 0 1 ∧
      ¬ IsLimitCNF (bsd f) ∧ cnfDeg (bsd f) = 1 ∧
      Order.IsSuccLimit ((Ordinal.omega0 : Ordinal.{u}) ^ 2 + Ordinal.omega0) ∧
      finOrdDeg ((Ordinal.omega0 : Ordinal.{u}) ^ 2 + Ordinal.omega0) = 2 ∧
      condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ 2 + Ordinal.omega0) = Ordinal.omega0 + 1 ∧
      ¬ Order.IsSuccLimit (condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ 2 + Ordinal.omega0)) ∧
      finOrdDeg (condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ 2 + Ordinal.omega0)) = 1 := by
  let f : FiniteDegCNF := Finsupp.single 2 1 + Finsupp.single 1 1
  have hf_ne : f ≠ 0 := fun h0 ↦ by have h2 := DFunLike.congr_fun h0 2; simp [f] at h2
  have hdeg : cnfDeg f = 2 := le_antisymm
    (cnfDeg_le_iff.mpr fun i hi ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; omega)
    (le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr (by simp [f])))
  have hbsd : bsd f = Finsupp.single 1 1 + Finsupp.single 0 1 := by
    ext j; rcases j with _ | _ | k <;> simp [f]
  have hf_eval : cnfEvalFin.{u} f = (Ordinal.omega0 : Ordinal.{u}) ^ 2 + Ordinal.omega0 := by
    simpa [f] using cnfEvalFin_single_add_single_of_gt.{u} (a := 1) (b := 1) (by decide : 1 < 2)
  have hcond : condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ 2 + Ordinal.omega0) =
      Ordinal.omega0 + 1 := by
    rw [← hf_eval, ← cnfEvalFin_bsd, hbsd]
    simpa using cnfEvalFin_single_add_single_of_gt.{u} (a := 1) (b := 1) (by decide : 0 < 1)
  have hposlim : IsPosLimitCNF f := isPosLimitCNF_iff.mpr ⟨hf_ne, by simp [f]⟩
  refine ⟨hposlim, hdeg, hbsd, by simp, by rw [cnfDeg_bsd, hdeg], ?_, ?_, hcond, ?_, ?_⟩
  · rw [← hf_eval, ← phiInv_coe]; exact (isPosLimitCNF_phi_iff (phiInv.{u} f)).mp
      (by simpa [phi_phiInv] using hposlim)
  · rw [← hf_eval, finOrdDeg_cnfEvalFin, hdeg]
  · rw [hcond]; exact Order.not_isSuccLimit_succ Ordinal.omega0
  · rw [← hf_eval, ← cnfEvalFin_bsd, finOrdDeg_cnfEvalFin, cnfDeg_bsd, hdeg]

end GeneralQuasiLinearity

section RightScalarMultiplication

private lemma natCast_mul_omega0 {p : ℕ} (hp : 0 < p) :
    (p : Ordinal.{u}) * Ordinal.omega0 = Ordinal.omega0 := by
  refine le_antisymm ?_
    (Ordinal.le_mul_right _ (pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne')))
  rw [Ordinal.mul_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
  intro b hb; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb
  rw [← Ordinal.natCast_mul]; exact (Ordinal.natCast_lt_omega0 (p * n)).le

/-- Right multiplication of a positive `ω`-power by a positive natural number does nothing:
`lexMul (ω ^ i) p = ω ^ i` for `i > 0` and `p > 0` (L991). -/
theorem lexMul_omega0_pow_natCast {i p : ℕ} (hi : 0 < i) (hp : 0 < p) :
    lexMul ((Ordinal.omega0 : Ordinal.{u}) ^ i) (p : Ordinal.{u}) = Ordinal.omega0 ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [lexMul_def, show k.succ = 1 + k from Nat.add_comm k 1, pow_add, pow_one, ← mul_assoc,
    natCast_mul_omega0 hp]

private lemma lexMul_finDegSum_natCast (c : ℕ → ℕ) (n : ℕ) {p : ℕ} (hp : 0 < p) :
    lexMul (finDegSum.{u} c n) (p : Ordinal.{u}) =
      finDegSum.{u} (fun i ↦ if i = 0 then c 0 * p else c i) n := by
  induction n with
  | zero => simp [lexMul_def, mul_comm, Ordinal.natCast_mul]
  | succ k ih =>
    rw [finDegSum_succ, add_lexMul, lexMul_assoc, lexMul_omega0_pow_natCast (Nat.succ_pos k) hp,
      ih, finDegSum_succ]; simp

/-- Explicit CNF formula for right scalar multiplication by `0 < p`:
`cnfRightMul f p = f.update 0 (f 0 * p)`. -/
theorem cnfRightMul_eq_update_zero (f : FiniteDegCNF) {p : ℕ} (hp : 0 < p) :
    cnfRightMul f p = f.update 0 (f 0 * p) := by
  apply cnfEvalFin_injective.{0}
  rw [cnfEvalFin_cnfRightMul, cnfEvalFin_eq_finDegSum_cnfDeg,
    lexMul_finDegSum_natCast f (cnfDeg f) hp,
    cnfEvalFin_eq_finDegSum (f.update 0 (f 0 * p)) (m := cnfDeg f) fun i hi ↦ by
      rcases eq_or_ne i 0 with rfl | hne
      · exact Nat.zero_le _
      · exact le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr (by
          simpa [Finsupp.update_apply, hne] using Finsupp.mem_support_iff.mp hi))]
  exact finDegSum_congr fun i _ ↦ by cases i <;> simp

/-- Pointwise coefficients of `cnfRightMul f p` when `0 < p`. -/
theorem cnfRightMul_apply (f : FiniteDegCNF) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    cnfRightMul f p i = if i = 0 then f 0 * p else f i := by
  rw [cnfRightMul_eq_update_zero f hp, Finsupp.update_apply]

/-- Right multiplication by scalars `0 < p` preserves `bsd`
(`\label{right multiplication by scalars mod finite does nothing}`, L986–1002). -/
theorem bsd_cnfRightMul (f : FiniteDegCNF) {p : ℕ} (hp : 0 < p) :
    bsd (cnfRightMul f p) = bsd f := by
  ext j; cases j with
  | zero =>
    rw [bsd_apply_zero, bsd_apply_zero, cnfRightMul_apply f hp 1, cnfRightMul_apply f hp 0]
    simp [hp.ne']
  | succ k =>
    rw [bsd_apply_succ, bsd_apply_succ, cnfRightMul_apply f hp (k + 2)]; simp

/-- Ordinal form of `\label{right multiplication by scalars mod finite does nothing}`:
for any finite-degree `α` and `0 < p`, `condenseOrd (lexMul α p) = condenseOrd α`. -/
theorem condenseOrd_lexMul_natCast_right {α : Ordinal.{u}} (hα : HasFiniteDeg α)
    {p : ℕ} (hp : 0 < p) :
    condenseOrd (lexMul α (p : Ordinal.{u})) = condenseOrd α := by
  have h := congrArg cnfEvalFin.{u} (bsd_cnfRightMul (phi ⟨α, hα⟩) hp)
  rwa [cnfEvalFin_bsd_cnfRightMul, cnfEvalFin_bsd, cnfEvalFin_phi] at h

/-- Sharpness check for `0 < p`: right multiplication by `p = 0` collapses `bsd` to `0`. -/
theorem bsd_cnfRightMul_zero_ne {f : FiniteDegCNF} (hf : f ≠ 0) :
    bsd (cnfRightMul f 0) ≠ bsd f := by
  rw [cnfRightMul_zero_right, bsd_zero]; intro heq
  rcases Nat.eq_zero_or_pos (cnfDeg f) with hdeg | hdeg
  · have hf0 : f 0 ≠ 0 := by simpa [hdeg] using (apply_cnfDeg_pos hf).ne'
    have h0 := DFunLike.congr_fun heq 0; simp [bsd_apply_zero, hf0] at h0
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdeg.ne'
    have hpos : f (k + 1) ≠ 0 := by simpa [hk] using (apply_cnfDeg_pos hf).ne'
    have hk' := DFunLike.congr_fun heq k
    cases k with
    | zero => rw [Nat.zero_add] at hpos; simp [bsd_apply_zero] at hk'; omega
    | succ m => simp [bsd_apply_succ] at hk'; exact hpos hk'.symm

end RightScalarMultiplication

end Papers.arxiv_2505_01936
