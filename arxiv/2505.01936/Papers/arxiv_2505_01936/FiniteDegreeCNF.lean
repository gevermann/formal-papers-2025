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

public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2505_01936.FiniteDegreeOrdinals

/-!
# Finite Condensation Derivatives on Finite-Degree Cantor Normal Forms

Formalizes `FiniteDegCNF` (`ℕ →₀ ℕ`), the bijection `phiEquiv : FiniteDegOrd ≃ FiniteDegCNF`
(`Φ` / `Φ⁻¹`), sequence encoding `cnfToSeq`, formal derivative `bsd` (`\partial_F`), induced
ordinal derivative `bsdDagger` (`\partial_F^\dagger`), conjugation `adPhi` (`\mathrm{Ad}_\Phi`),
quasi-linearity on individual CNFs, antiderivatives `bsi` (`\partial_F^\star`), and the
limit-ordinal inverse analysis (Erratum 4), anchored to §6 of
`linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`).

## Main declarations

- Carriers & encoding: `FiniteDegCNF`, `FiniteDegOrd`, `cnfEvalFin`, `hasFiniteDeg_cnfEvalFin`,
  `phi`, `phiInv`, `phiEquiv`, `phi_phiInv`, `phiInv_phi`, `cnfDeg`, `finOrdDeg_cnfEvalFin`,
  `cnfToSeq`, `cnfToSeq_injective`.
- Derivative & diagram: `bsd`, `bsd_apply_zero`, `bsd_apply_succ`, `bsd_zero`, `bsd_single_zero`,
  `bsd_single_succ`, `cnfDeg_bsd`, `bsdDagger`, `phi_bsdDagger`,
  `bsdDagger_eq_phiInv_comp_bsd_comp_phi`, `adPhi`, `adPhi_bsd`, `adPhi_comp`,
  `iterate_bsdDagger_eq_adPhi_iterate`, `bsd_eq_sum_single_add`, `bsd_eq_sum_single_add'`,
  `phiInv_bsd_eq_sum_add`.
- Integrals: `bsi`, `mem_bsi_iff`, `cnfShift`, `cnfShiftPredAdd`, `bsi_zero`,
  `bsi_eq_singleton_of_apply_zero_eq_zero`, `bsi_eq_insert_of_apply_zero_ne_zero`,
  `bsi_eq_cases`, `bsi_single_zero_one`, `bsi_single_zero_of_one_lt`, `bsiOrd`,
  `phiInv_bsi_eq_cases`.
- Limit inverse & Erratum 4: `IsLimitCNF`, `IsPosLimitCNF`, `isLimitCNF_phi_iff`,
  `isPosLimitCNF_phi_iff`, `bsiLimit`, `bsi_eq_singleton_of_isLimitCNF`,
  `erratum_bsd_not_closed_on_limits`, `erratum_bsi_bsd_not_singleton_on_limit`,
  `bsd_bsiLimit`, `bsiLimit_bsd_of_isLimitCNF`, `bsd_injOn_isLimitCNF`,
  `bsdLimitEquiv`, `bsi_bsd_eq_singleton_iff`, `bsi_bsd_eq_self_singleton_iff`,
  `bsi_bsd_infinite_iff`, `bsiLimit_not_surjective_on_isLimitCNF`.

## Source correspondence (`arXiv:2505.01936v4`, §6)

- §6 intro, `Φ` / `Φ⁻¹`, `bsd†`, `Ad_Φ` (L641–645, L694–713): `FiniteDegCNF`, `FiniteDegOrd`,
  `cnfEvalFin`, `cnfDeg`, `cnfToSeq`, `cnfToSeq_injective`, `bsd`, `phi`, `phiInv`, `phiEquiv`,
  `bsdDagger`, `phi_bsdDagger`, `bsdDagger_eq_phiInv_comp_bsd_comp_phi`, `adPhi`, `adPhi_bsd`,
  `adPhi_comp`, `iterate_bsdDagger_eq_adPhi_iterate`.
- `\label{bsd is almost a linear operator on individual alpha}` (L649–655): `bsd_eq_sum_single_add`,
  `bsd_eq_sum_single_add'`, `phiInv_bsd_eq_sum_add`.
- `\label{BS integrals}` (L659–676): `bsi`, `bsi_zero`, `bsi_single_zero_one`,
  `bsi_single_zero_of_one_lt`, `cnfShift`, `cnfShiftPredAdd`,
  `bsi_eq_singleton_of_apply_zero_eq_zero`, `bsi_eq_insert_of_apply_zero_ne_zero`,
  `bsi_eq_cases`, `bsiOrd`, `phiInv_bsi_eq_cases`.
- `\label{bsi as an inverse}` (L684–688): `IsLimitCNF`, `IsPosLimitCNF`, `isLimitCNF_phi_iff`,
  `bsiLimit`, `bsi_eq_singleton_of_isLimitCNF`, `erratum_bsd_not_closed_on_limits`,
  `erratum_bsi_bsd_not_singleton_on_limit`, `bsd_bsiLimit`,
  `bsiLimit_bsd_of_isLimitCNF`, `bsd_injOn_isLimitCNF`, `bsdLimitEquiv`,
  `bsi_bsd_eq_singleton_iff`, `bsiLimit_not_surjective_on_isLimitCNF`.

## Formalization Notes

- Notation typos: L641 writes `\sum_{i=0}^n a_{n-i} \omega^i` for `\omega^{n-i}`; L654 writes
  `c_0 = 1` for `c_\alpha = 1`.
- `\label{bsi as an inverse}` (L686–688): `bsi` is single-valued on `{f | f 0 = 0}` (`bsiLimit`),
  giving `bsd_injOn_isLimitCNF` and `bsdLimitEquiv`; however, `bsd` leaves limit CNFs
  (`erratum_bsd_not_closed_on_limits`, `ω^2 + ω ↦ ω + 1`), `bsiLimit` misses `ω`
  (`bsiLimit_not_surjective_on_isLimitCNF`), and `bsi (bsd f)` is infinite iff `f 1 ≠ 0`
  (`erratum_bsi_bsd_not_singleton_on_limit`, `bsi_bsd_eq_singleton_iff`).
-/

public section

namespace Papers.arxiv_2505_01936

universe u

section CanonicalCarriersAndSequenceEncoding

/-- Formal base-`ω` Cantor normal form polynomials of finite degree `\omega[\omega]^\omega_{CNF}`,
represented as finitely supported functions `ℕ →₀ ℕ`. -/
abbrev FiniteDegCNF : Type := ℕ →₀ ℕ
/-- Ordinals of finite degree `{α : Ordinal // HasFiniteDeg α}` (`α < ω ^ ω`). -/
abbrev FiniteDegOrd : Type (u + 1) := {α : Ordinal.{u} // HasFiniteDeg α}

/-- Evaluation of `f : FiniteDegCNF` as an ordinal via base-`ω` Cantor normal form. -/
noncomputable def cnfEvalFin (f : FiniteDegCNF) : Ordinal.{u} :=
  Ordinal.cnfEval (f.mapDomain (Nat.cast : ℕ → Ordinal.{u}))
/-- Definitional formula for `cnfEvalFin`. -/
theorem cnfEvalFin_def (f : FiniteDegCNF) :
    cnfEvalFin.{u} f = Ordinal.cnfEval (f.mapDomain (Nat.cast : ℕ → Ordinal.{u})) := by rfl
/-- Evaluating `0 : FiniteDegCNF` yields `0`. -/
@[simp, grind =] theorem cnfEvalFin_zero : cnfEvalFin.{u} 0 = 0 := by simp [cnfEvalFin_def]
/-- `Ordinal.cnfCoeff` of `cnfEvalFin f` is `f.mapDomain Nat.cast`. -/
theorem cnfCoeff_cnfEvalFin (f : FiniteDegCNF) :
    Ordinal.cnfCoeff (cnfEvalFin.{u} f) = f.mapDomain (Nat.cast : ℕ → Ordinal.{u}) := by
  rw [cnfEvalFin_def, Ordinal.cnfCoeff_cnfEval]
/-- The `i`-th base-`ω` CNF coefficient of `cnfEvalFin f` equals `f i`. -/
@[simp, grind =] theorem cnfCoeff_cnfEvalFin_natCast (f : FiniteDegCNF) (i : ℕ) :
    Ordinal.cnfCoeff (cnfEvalFin.{u} f) (i : Ordinal.{u}) = f i := by
  rw [cnfCoeff_cnfEvalFin, Finsupp.mapDomain_apply_of_injective Nat.cast_injective]
/-- Evaluating a single monomial `Finsupp.single n k` gives `lexMul k (ω ^ n)`. -/
@[simp, grind =] theorem cnfEvalFin_single (n k : ℕ) :
    cnfEvalFin.{u} (Finsupp.single n k) = lexMul (k : Ordinal.{u}) (Ordinal.omega0 ^ n) := by
  rw [cnfEvalFin_def, Finsupp.mapDomain_single, cnfEval_single_eq_lexMul, Ordinal.opow_natCast]
/-- Every `cnfEvalFin f` has finite degree (`< ω ^ ω`). -/
theorem hasFiniteDeg_cnfEvalFin (f : FiniteDegCNF) : HasFiniteDeg (cnfEvalFin.{u} f) := by
  rw [hasFiniteDeg_iff_mem_support_lt_omega0, cnfCoeff_cnfEvalFin]; intro e he; classical
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support he) with ⟨i, _, rfl⟩
  exact Ordinal.natCast_lt_omega0 i
/-- `cnfEvalFin f` equals `finDegSum f m` whenever all support exponents of `f` are `≤ m`. -/
theorem cnfEvalFin_eq_finDegSum (f : FiniteDegCNF) {m : ℕ} (hm : ∀ i ∈ f.support, i ≤ m) :
    cnfEvalFin.{u} f = finDegSum f m := by
  rw [← Ordinal.cnfCoeff_inj]; ext e
  by_cases he : ∃ i ≤ m, e = (i : Ordinal.{u})
  · rcases he with ⟨i, hi, rfl⟩; rw [cnfCoeff_cnfEvalFin_natCast, cnfCoeff_finDegSum_natCast hi]
  · rw [cnfCoeff_finDegSum_eq_zero (fun i hi h ↦ he ⟨i, hi, h⟩)]
    by_cases hrange : e ∈ Set.range (Nat.cast : ℕ → Ordinal.{u})
    · obtain ⟨i, rfl⟩ := hrange; rw [cnfCoeff_cnfEvalFin_natCast]
      exact Finsupp.notMem_support_iff.mp fun hi ↦ he ⟨i, hm i hi, rfl⟩
    · rw [cnfCoeff_cnfEvalFin, Finsupp.mapDomain_of_notMem_range _ _ hrange]

/-- Canonical map `Φ : FiniteDegOrd → FiniteDegCNF` extracting base-`ω` CNF coefficients. -/
noncomputable def phi (α : FiniteDegOrd.{u}) : FiniteDegCNF :=
  (Ordinal.cnfCoeff α.1).comapDomain (Nat.cast : ℕ → Ordinal.{u})
    (Nat.cast_injective.injOn.mono (Set.subset_univ _))
/-- Definitional formula for `phi`. -/
theorem phi_def (α : FiniteDegOrd.{u}) : phi α = (Ordinal.cnfCoeff α.1).comapDomain
    (Nat.cast : ℕ → Ordinal.{u}) (Nat.cast_injective.injOn.mono (Set.subset_univ _)) := by rfl
/-- Pointwise evaluation of `phi α` at `i : ℕ`. -/
@[simp, grind =] theorem phi_apply (α : FiniteDegOrd.{u}) (i : ℕ) :
    phi α i = Ordinal.cnfCoeff α.1 (i : Ordinal.{u}) := by rfl
/-- Inverse map `Φ⁻¹ : FiniteDegCNF → FiniteDegOrd`. -/
noncomputable def phiInv (f : FiniteDegCNF) : FiniteDegOrd.{u} :=
  ⟨cnfEvalFin.{u} f, hasFiniteDeg_cnfEvalFin f⟩
/-- Definitional formula for `phiInv`. -/
theorem phiInv_def (f : FiniteDegCNF) :
    phiInv.{u} f = ⟨cnfEvalFin.{u} f, hasFiniteDeg_cnfEvalFin f⟩ := by rfl
/-- Underlying ordinal value of `phiInv f`. -/
@[simp, grind =] theorem phiInv_coe (f : FiniteDegCNF) :
    (phiInv.{u} f : Ordinal.{u}) = cnfEvalFin.{u} f := by rfl
/-- Right inverse identity `Φ (Φ⁻¹ f) = f`. -/
@[simp, grind =] theorem phi_phiInv (f : FiniteDegCNF) : phi (phiInv.{u} f) = f := by
  ext i; rw [phi_apply, phiInv_coe, cnfCoeff_cnfEvalFin_natCast]
/-- Left inverse identity `Φ⁻¹ (Φ α) = α`. -/
@[simp, grind =] theorem phiInv_phi (α : FiniteDegOrd.{u}) : phiInv (phi α) = α := by
  apply Subtype.ext; rw [phiInv_coe, ← Ordinal.cnfCoeff_inj]; ext e
  by_cases he : e ∈ Set.range (Nat.cast : ℕ → Ordinal.{u})
  · obtain ⟨i, rfl⟩ := he; rw [cnfCoeff_cnfEvalFin_natCast, phi_apply]
  · rw [cnfCoeff_cnfEvalFin, Finsupp.mapDomain_of_notMem_range _ _ he]; symm; by_contra hne
    obtain ⟨i, hi⟩ := Ordinal.lt_omega0.mp (hasFiniteDeg_iff_mem_support_lt_omega0.mp α.2 e
      (Finsupp.mem_support_iff.mpr hne))
    exact he ⟨i, hi.symm⟩
/-- Canonical bijection `FiniteDegOrd.{u} ≃ FiniteDegCNF`. -/
noncomputable def phiEquiv : FiniteDegOrd.{u} ≃ FiniteDegCNF where
  toFun := phi; invFun := phiInv; left_inv := phiInv_phi; right_inv := phi_phiInv
/-- Forward evaluation of `phiEquiv` is `phi`. -/
@[simp, grind =] theorem phiEquiv_apply (α : FiniteDegOrd.{u}) :
    phiEquiv α = phi α := by rfl
/-- Inverse evaluation of `phiEquiv` is `phiInv`. -/
@[simp, grind =] theorem phiEquiv_symm_apply (f : FiniteDegCNF) :
    phiEquiv.{u}.symm f = phiInv.{u} f := by rfl
/-- `phi` is injective. -/
theorem phi_injective : Function.Injective phi.{u} := phiEquiv.injective
/-- `phiInv` is injective. -/
theorem phiInv_injective : Function.Injective phiInv.{u} := phiEquiv.symm.injective
/-- `phi α = 0` iff `α.1 = 0`. -/
@[simp, grind =] theorem phi_eq_zero_iff {α : FiniteDegOrd.{u}} : phi α = 0 ↔ α.1 = 0 :=
  ⟨fun h ↦ by simpa using congrArg (fun f ↦ (phiInv.{u} f).1) h, fun h ↦ by ext i; simp [h]⟩

/-- Degree of `f : FiniteDegCNF` (`0` for `f = 0`, else max exponent in `f.support`). -/
def cnfDeg (f : FiniteDegCNF) : ℕ := f.support.sup id
/-- Definitional formula for `cnfDeg`. -/
theorem cnfDeg_def (f : FiniteDegCNF) : cnfDeg f = f.support.sup id := by rfl
/-- `cnfDeg 0 = 0`. -/
@[simp, grind =] theorem cnfDeg_zero : cnfDeg 0 = 0 := by simp [cnfDeg_def]
/-- Every exponent in `f.support` is bounded by `cnfDeg f`. -/
theorem le_cnfDeg_of_mem_support {f : FiniteDegCNF} {i : ℕ} (hi : i ∈ f.support) :
    i ≤ cnfDeg f := Finset.le_sup (f := id) hi
/-- Characterization of `cnfDeg f ≤ n`. -/
theorem cnfDeg_le_iff {f : FiniteDegCNF} {n : ℕ} :
    cnfDeg f ≤ n ↔ ∀ i ∈ f.support, i ≤ n := Finset.sup_le_iff
/-- Coefficients of `f` strictly above `cnfDeg f` vanish. -/
theorem apply_eq_zero_of_cnfDeg_lt {f : FiniteDegCNF} {i : ℕ} (hi : cnfDeg f < i) : f i = 0 := by
  by_contra hne; exact hi.not_ge (le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr hne))
/-- For nonzero `f : FiniteDegCNF`, the leading coefficient `f (cnfDeg f)` is positive. -/
theorem apply_cnfDeg_pos {f : FiniteDegCNF} (hf : f ≠ 0) : 0 < f (cnfDeg f) := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup f.support (Finsupp.support_nonempty_iff.mpr hf) id
  rw [cnfDeg_def, heq]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
/-- Degree of a nonzero monomial `Finsupp.single n k` is `n`. -/
@[simp, grind =] theorem cnfDeg_single {n k : ℕ} (hk : k ≠ 0) :
    cnfDeg (Finsupp.single n k) = n := by simp [cnfDeg_def, Finsupp.support_single, hk]
/-- `cnfEvalFin f` equals `finDegSum f (cnfDeg f)`. -/
theorem cnfEvalFin_eq_finDegSum_cnfDeg (f : FiniteDegCNF) :
    cnfEvalFin.{u} f = finDegSum f (cnfDeg f) :=
  cnfEvalFin_eq_finDegSum f fun _ hi ↦ le_cnfDeg_of_mem_support hi

private lemma omega0_pow_le_finDegSum_self {c : ℕ → ℕ} {m : ℕ} (hc : 0 < c m) :
    (Ordinal.omega0 : Ordinal.{u}) ^ (m : Ordinal.{u}) ≤ finDegSum c m := by
  rw [Ordinal.opow_natCast]; cases m with
  | zero => rw [pow_zero, finDegSum_zero]; exact Nat.one_le_cast.mpr hc
  | succ k => rw [finDegSum_succ, lexMul_def]; exact (Ordinal.le_mul_left _
      (by simpa using (Nat.cast_lt (α := Ordinal.{u})).mpr hc)).trans le_self_add
/-- `finOrdDeg (cnfEvalFin f)` agrees with `cnfDeg f`. -/
@[simp, grind =] theorem finOrdDeg_cnfEvalFin (f : FiniteDegCNF) :
    finOrdDeg (cnfEvalFin.{u} f) = cnfDeg f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hle : (Ordinal.omega0 : Ordinal.{u}) ^ (cnfDeg f : Ordinal.{u}) ≤ cnfEvalFin.{u} f :=
      cnfEvalFin_eq_finDegSum_cnfDeg f ▸ omega0_pow_le_finDegSum_self (apply_cnfDeg_pos hf)
    have hlt : cnfEvalFin.{u} f < (Ordinal.omega0 : Ordinal.{u}) ^ (cnfDeg f + 1 : ℕ) :=
      cnfEvalFin_eq_finDegSum_cnfDeg f ▸ finDegSum_lt_omega0_pow_succ f (cnfDeg f)
    rw [← Ordinal.opow_natCast, Nat.cast_add_one] at hlt
    rw [finOrdDeg_def, ordDeg_def, (Ordinal.log_eq_iff Ordinal.one_lt_omega0
      ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le hle).ne' (cnfDeg f : Ordinal.{u})).mpr
      ⟨hle, hlt⟩, Ordinal.card_nat, Cardinal.toNat_natCast]
/-- `finOrdDeg (phiInv f).1` agrees with `cnfDeg f`. -/
theorem finOrdDeg_phiInv (f : FiniteDegCNF) : finOrdDeg (phiInv.{u} f).1 = cnfDeg f := by simp
/-- `cnfDeg (phi α)` agrees with `finOrdDeg α.1`. -/
@[simp, grind =] theorem cnfDeg_phi (α : FiniteDegOrd.{u}) :
    cnfDeg (phi α) = finOrdDeg α.1 := by rw [← finOrdDeg_phiInv.{u} (phi α), phiInv_phi]

/-- Sequence encoding of `FiniteDegCNF` into `List ℕ`: `0 ↦ []` and nonzero `f` of degree `n` to
`[n, f n, f (n - 1), ..., f 0]`. -/
def cnfToSeq (f : FiniteDegCNF) : List ℕ :=
  if f.support = ∅ then [] else cnfDeg f :: ((List.range (cnfDeg f + 1)).reverse.map f)
/-- Definitional formula for `cnfToSeq`. -/
theorem cnfToSeq_def (f : FiniteDegCNF) : cnfToSeq f = if f.support = ∅ then [] else
    cnfDeg f :: ((List.range (cnfDeg f + 1)).reverse.map f) := by rfl
/-- `cnfToSeq 0 = []`. -/
@[simp, grind =] theorem cnfToSeq_zero : cnfToSeq 0 = [] := by simp [cnfToSeq_def]
/-- Explicit sequence formula for nonzero `f : FiniteDegCNF`. -/
theorem cnfToSeq_of_ne_zero {f : FiniteDegCNF} (hf : f ≠ 0) :
    cnfToSeq f = cnfDeg f :: ((List.range (cnfDeg f + 1)).reverse.map f) := by
  simp [cnfToSeq_def, Finsupp.support_eq_empty, hf]
/-- `cnfToSeq : FiniteDegCNF → List ℕ` is injective. -/
theorem cnfToSeq_injective : Function.Injective cnfToSeq := by
  intro f g h; by_cases hf : f = 0
  · subst hf; by_contra hg
    have hlen := congrArg List.length h; simp [cnfToSeq_of_ne_zero (fun h0 ↦ hg h0.symm)] at hlen
  · have hg : g ≠ 0 := fun h0 ↦ by simpa [h0, cnfToSeq_of_ne_zero hf] using congrArg List.length h
    rw [cnfToSeq_of_ne_zero hf, cnfToSeq_of_ne_zero hg] at h
    injection h with hdeg htail; rw [hdeg] at htail; ext i; by_cases hi : i ≤ cnfDeg g
    · exact List.map_inj_left.mp htail i
        (List.mem_reverse.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hi)))
    · rw [not_le] at hi; rw [apply_eq_zero_of_cnfDeg_lt (hdeg ▸ hi), apply_eq_zero_of_cnfDeg_lt hi]

end CanonicalCarriersAndSequenceEncoding

section FiniteCondensationDerivative

/-- Formal finite condensation derivative `\partial_F` (`bsd`) on `FiniteDegCNF`: drops each
positive exponent `i ≥ 1` to `i - 1`, and sends a nonzero constant term to `1`. -/
noncomputable def bsd (f : FiniteDegCNF) : FiniteDegCNF :=
  f.comapDomain (· + 1) (Nat.succ_injective.injOn.mono (Set.subset_univ _)) +
    if f 0 = 0 then 0 else Finsupp.single 0 1
/-- Definitional formula for `bsd`. -/
theorem bsd_def (f : FiniteDegCNF) : bsd f =
    f.comapDomain (· + 1) (Nat.succ_injective.injOn.mono (Set.subset_univ _)) +
      if f 0 = 0 then 0 else Finsupp.single 0 1 := by rfl
/-- Constant coefficient of `bsd f`: `f 1 + c_f` (`0` if `f 0 = 0`, else `1`). -/
@[simp, grind =] theorem bsd_apply_zero (f : FiniteDegCNF) :
    bsd f 0 = f 1 + (if f 0 = 0 then 0 else 1) := by
  rw [bsd_def, Finsupp.add_apply, Finsupp.comapDomain_apply]; split_ifs <;> simp
/-- Higher coefficients (`j + 1`) of `bsd f` equal `f (j + 2)`. -/
@[simp, grind =] theorem bsd_apply_succ (f : FiniteDegCNF) (j : ℕ) :
    bsd f (j + 1) = f (j + 2) := by
  rw [bsd_def, Finsupp.add_apply, Finsupp.comapDomain_apply]; split_ifs <;> simp
/-- `bsd 0 = 0`. -/
@[simp, grind =] theorem bsd_zero : bsd 0 = 0 := by ext j; cases j <;> simp
/-- Derivative of a constant monomial `Finsupp.single 0 k`. -/
@[simp, grind =] theorem bsd_single_zero (k : ℕ) :
    bsd (Finsupp.single 0 k) = if k = 0 then 0 else Finsupp.single 0 1 := by
  ext j; cases j with | zero => by_cases hk : k = 0 <;> simp [hk] | succ j => split_ifs <;> simp
/-- Derivative of a positive-degree monomial `Finsupp.single (n + 1) k`. -/
@[simp, grind =] theorem bsd_single_succ (n k : ℕ) :
    bsd (Finsupp.single (n + 1) k) = Finsupp.single n k := by
  ext j; cases j <;> simp [Finsupp.single_apply, eq_comm]
/-- Degree of `bsd f` equals `cnfDeg f - 1`. -/
@[simp, grind =] theorem cnfDeg_bsd (f : FiniteDegCNF) : cnfDeg (bsd f) = cnfDeg f - 1 := by
  apply le_antisymm
  · rw [cnfDeg_le_iff]; intro i hi; cases i with
    | zero => exact Nat.zero_le _
    | succ k => exact Nat.sub_le_sub_right (le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr
        (by simpa [bsd_apply_succ] using Finsupp.mem_support_iff.mp hi))) 1
  · cases hdeg : cnfDeg f with
    | zero => exact Nat.zero_le _
    | succ m =>
      have hm : 0 < f (m + 1) := hdeg ▸ apply_cnfDeg_pos (fun h0 ↦ by simp [h0] at hdeg)
      have hpos : 0 < bsd f m := by
        cases m with
        | zero => exact bsd_apply_zero f ▸ Nat.add_pos_left hm _
        | succ k => exact (bsd_apply_succ f k).symm ▸ hm
      simpa using le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr hpos.ne')

/-- Induced ordinal finite condensation derivative `\partial_F^\dagger` on `FiniteDegOrd`. -/
noncomputable def bsdDagger (α : FiniteDegOrd.{u}) : FiniteDegOrd.{u} :=
  ⟨condenseOrd α.1, α.2.condenseOrd⟩
/-- Definitional formula for `bsdDagger`. -/
theorem bsdDagger_def (α : FiniteDegOrd.{u}) :
    bsdDagger α = ⟨condenseOrd α.1, α.2.condenseOrd⟩ := by rfl
/-- Underlying ordinal of `bsdDagger α` is `condenseOrd α.1`. -/
@[simp, grind =] theorem bsdDagger_coe (α : FiniteDegOrd.{u}) :
    (bsdDagger α : Ordinal.{u}) = condenseOrd α.1 := by rfl
/-- Commutativity of the diagram (`Φ ∘ \partial_F^\dagger = \partial_F ∘ Φ`). -/
@[simp, grind =] theorem phi_bsdDagger (α : FiniteDegOrd.{u}) :
    phi (bsdDagger α) = bsd (phi α) := by
  ext j; cases j with
  | zero => rw [phi_apply, bsdDagger_coe, Nat.cast_zero, cnfCoeff_condenseOrd_zero α.2]; simp
  | succ j =>
    rw [phi_apply, bsdDagger_coe, cnfCoeff_condenseOrd_succ α.2 (Nat.succ_pos j),
      bsd_apply_succ, phi_apply]
/-- Commutative diagram formula `\partial_F^\dagger = Φ⁻¹ ∘ \partial_F ∘ Φ`. -/
theorem bsdDagger_eq_phiInv_comp_bsd_comp_phi (α : FiniteDegOrd.{u}) :
    bsdDagger α = phiInv (bsd (phi α)) := by rw [← phi_bsdDagger, phiInv_phi]
/-- Conjugation by `Φ⁻¹` sends `bsd` to `bsdDagger`. -/
theorem phiInv_bsd (f : FiniteDegCNF) : phiInv.{u} (bsd f) = bsdDagger (phiInv.{u} f) := by
  rw [bsdDagger_eq_phiInv_comp_bsd_comp_phi, phi_phiInv]
/-- `cnfEvalFin (bsd f) = condenseOrd (cnfEvalFin f)`. -/
theorem cnfEvalFin_bsd (f : FiniteDegCNF) :
    cnfEvalFin.{u} (bsd f) = condenseOrd (cnfEvalFin.{u} f) := congrArg Subtype.val (phiInv_bsd f)

/-- Adjoint conjugation `Ad_Φ(g) = Φ⁻¹ ∘ g ∘ Φ`. -/
noncomputable def adPhi (g : FiniteDegCNF → FiniteDegCNF) :
    FiniteDegOrd.{u} → FiniteDegOrd.{u} := fun α ↦ phiInv (g (phi α))
/-- Definitional formula for `adPhi`. -/
theorem adPhi_def (g : FiniteDegCNF → FiniteDegCNF) :
    adPhi.{u} g = fun α ↦ phiInv (g (phi α)) := by rfl
/-- Evaluation of `adPhi g α`. -/
@[simp, grind =] theorem adPhi_apply (g : FiniteDegCNF → FiniteDegCNF) (α : FiniteDegOrd.{u}) :
    adPhi g α = phiInv (g (phi α)) := by rfl
/-- Functoriality of `adPhi` under composition. -/
theorem adPhi_comp (g₁ g₂ : FiniteDegCNF → FiniteDegCNF) :
    adPhi.{u} (g₁ ∘ g₂) = adPhi.{u} g₁ ∘ adPhi.{u} g₂ := by funext α; simp
/-- `adPhi bsd = bsdDagger`. -/
@[simp, grind =] theorem adPhi_bsd : adPhi.{u} bsd = bsdDagger.{u} := by
  funext α; exact (bsdDagger_eq_phiInv_comp_bsd_comp_phi α).symm
/-- Iterating `bsdDagger` `n` times equals `adPhi (bsd^[n])`. -/
theorem iterate_bsdDagger_eq_adPhi_iterate (n : ℕ) :
    bsdDagger.{u}^[n] = adPhi.{u} (bsd^[n]) := by
  induction n with
  | zero => funext α; simp
  | succ n ih => rw [Function.iterate_succ, Function.iterate_succ, ih, ← adPhi_bsd, ← adPhi_comp]
/-- `phi` intertwines iterations of `bsdDagger` and `bsd`. -/
theorem phi_iterate_bsdDagger (n : ℕ) (α : FiniteDegOrd.{u}) :
    phi (bsdDagger^[n] α) = bsd^[n] (phi α) := by
  rw [iterate_bsdDagger_eq_adPhi_iterate, adPhi_apply, phi_phiInv]

private lemma finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → FiniteDegCNF) (k : ℕ) :
    (s.sum g) k = s.sum fun i ↦ g i k := by
  classical
  induction s using Finset.induction with | empty => simp | insert a s _ _ => simp [*]

private lemma bsd_eq_sum_Icc (f : FiniteDegCNF) :
    bsd f = ((Finset.Icc 1 (cnfDeg f)).sum fun i ↦ Finsupp.single (i - 1) (f i)) +
      (if f 0 = 0 then 0 else Finsupp.single 0 1) := by
  ext j; rw [Finsupp.add_apply, finset_sum_apply]
  by_cases hj : j + 1 ≤ cnfDeg f
  · rw [Finset.sum_eq_single (j + 1)]
    · cases j <;> split_ifs <;> simp_all
    · intro i hi _; have hi1 := (Finset.mem_Icc.mp hi).1; have hsub : i - 1 ≠ j := by omega
      simp [hsub]
    · exact fun h ↦ (h (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j, hj⟩)).elim
  · rw [Finset.sum_eq_zero]
    · cases j <;> split_ifs <;> simp_all [apply_eq_zero_of_cnfDeg_lt (not_le.mp hj)]
    · intro i hi; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi; have hsub : i - 1 ≠ j := by omega
      simp [hsub]
/-- Quasi-linearity of `bsd` on individual CNFs. -/
theorem bsd_eq_sum_single_add (f : FiniteDegCNF) :
    bsd f = ((Finset.Icc 1 (cnfDeg f)).sum fun i ↦ f i • bsd (Finsupp.single i 1)) +
      (if f 0 = 0 then 0 else Finsupp.single 0 1) := by
  rw [bsd_eq_sum_Icc f]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_one.trans_le
    (Finset.mem_Icc.mp hi).1).ne'
  rw [hm, Nat.succ_eq_add_one, bsd_single_succ, Nat.add_sub_cancel]
  ext k; simp [Finsupp.single_apply]
/-- Monomial-sum form of `\label{bsd is almost a linear operator on individual alpha}`. -/
theorem bsd_eq_sum_single_add' (f : FiniteDegCNF) :
    bsd f = ((Finset.Icc 1 (cnfDeg f)).sum fun i ↦ Finsupp.single (i - 1) (f i)) +
      (if f 0 = 0 then 0 else Finsupp.single 0 1) := bsd_eq_sum_Icc f

private lemma list_range_reverse_map_succ {α : Type*} (n : ℕ) (g : ℕ → α) :
    (List.range n).reverse.map (fun j ↦ g (j + 1)) = (List.range n).map (fun i ↦ g (n - i)) := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hin : i < n := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  congr 1; omega
/-- Ordinal form of `\label{bsd is almost a linear operator on individual alpha}` via `phiInv`. -/
theorem phiInv_bsd_eq_sum_add {f : FiniteDegCNF} (hdeg : 0 < cnfDeg f) :
    (phiInv.{u} (bsd f)).1 =
      ((List.range (cnfDeg f)).map fun i ↦ lexMul (f (cnfDeg f - i) : Ordinal.{u})
          (condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ (cnfDeg f - i)))).sum +
        (if f 0 = 0 then 0 else 1) ∧
    (phiInv.{u} (bsd f)).1 =
      ((List.range (cnfDeg f)).map fun i ↦ lexMul (f (cnfDeg f - i) : Ordinal.{u})
          ((Ordinal.omega0 : Ordinal.{u}) ^ (cnfDeg f - i - 1))).sum +
        (if f 0 = 0 then 0 else 1) := by
  suffices h1 : _ by
    refine ⟨h1, h1.trans (congrArg (· + _) (congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)))⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt (List.mem_range.mp hi)).ne'
    rw [hk, Nat.succ_eq_add_one, condenseOrd_omega0_pow_succ, Nat.add_sub_cancel]
  rw [phiInv_coe, cnfEvalFin_bsd, condenseOrd_of_hasFiniteDeg_pos (hasFiniteDeg_cnfEvalFin f)
    (by simpa using hdeg), ← Nat.cast_zero (R := Ordinal.{u})]
  simp only [finOrdDeg_cnfEvalFin, cnfCoeff_cnfEvalFin_natCast]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg.ne'
  rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel, finDegSum_def, ← list_range_reverse_map_succ
    (m + 1) (fun k ↦ lexMul (f k : Ordinal.{u}) (condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ k)))]
  exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun j _ ↦
    by rw [condenseOrd_omega0_pow_succ]))

end FiniteCondensationDerivative

section FiniteCondensationIntegrals

/-- Antiderivative set `\partial_F^\star(f) = {g | bsd g = f}`. -/
def bsi (f : FiniteDegCNF) : Set FiniteDegCNF := {g | bsd g = f}
/-- Definitional formula for `bsi`. -/
theorem bsi_def (f : FiniteDegCNF) : bsi f = {g | bsd g = f} := by rfl
/-- Membership characterization for `bsi`. -/
@[simp, grind =] theorem mem_bsi_iff {f g : FiniteDegCNF} : g ∈ bsi f ↔ bsd g = f := by
  rw [bsi_def, Set.mem_ofPred_eq]

/-- Upward exponent shift on `FiniteDegCNF`: `0 ↦ 0` and `j + 1 ↦ f j`. -/
noncomputable def cnfShift (f : FiniteDegCNF) : FiniteDegCNF := f.mapDomain (· + 1)
/-- Definitional formula for `cnfShift`. -/
theorem cnfShift_def (f : FiniteDegCNF) : cnfShift f = f.mapDomain (· + 1) := by rfl
/-- `cnfShift f 0 = 0`. -/
@[simp, grind =] theorem cnfShift_apply_zero (f : FiniteDegCNF) : cnfShift f 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range f 0 (by rintro ⟨j, hj⟩; exact Nat.succ_ne_zero j hj)
/-- `cnfShift f (j + 1) = f j`. -/
@[simp, grind =] theorem cnfShift_apply_succ (f : FiniteDegCNF) (j : ℕ) :
    cnfShift f (j + 1) = f j := Finsupp.mapDomain_apply_of_injective Nat.succ_injective f j
/-- `cnfShift 0 = 0`. -/
@[simp, grind =] theorem cnfShift_zero : cnfShift 0 = 0 := by
  rw [cnfShift_def, Finsupp.mapDomain_zero]
/-- `cnfShift` shifts a monomial up by `1`. -/
@[simp, grind =] theorem cnfShift_single (n k : ℕ) :
    cnfShift (Finsupp.single n k) = Finsupp.single (n + 1) k := by
  rw [cnfShift_def, Finsupp.mapDomain_single]
/-- `cnfShift` is injective. -/
theorem cnfShift_injective : Function.Injective cnfShift :=
  Finsupp.mapDomain_injective Nat.succ_injective
/-- Degree of `cnfShift f`. -/
@[simp, grind =] theorem cnfDeg_cnfShift (f : FiniteDegCNF) :
    cnfDeg (cnfShift f) = if f = 0 then 0 else cnfDeg f + 1 := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]; apply le_antisymm
    · rw [cnfDeg_le_iff]; intro i hi; cases i with
      | zero => exact Nat.zero_le _
      | succ j => exact Nat.succ_le_succ (le_cnfDeg_of_mem_support
          (Finsupp.mem_support_iff.mpr (by simpa using Finsupp.mem_support_iff.mp hi)))
    · exact le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr (by
        rw [cnfShift_apply_succ]; exact (apply_cnfDeg_pos hf).ne'))
/-- `cnfShift` is a right inverse to `bsd` on all `FiniteDegCNF`. -/
@[simp, grind =] theorem bsd_cnfShift (f : FiniteDegCNF) : bsd (cnfShift f) = f := by
  ext j; cases j <;> simp

private lemma finDegSum_cnfShift_succ (f : FiniteDegCNF) (n : ℕ) :
    finDegSum.{u} (cnfShift f) (n + 1) = lexMul (finDegSum.{u} f n) Ordinal.omega0 := by
  induction n with
  | zero => simp [finDegSum_succ]
  | succ k ih =>
    rw [finDegSum_succ, cnfShift_apply_succ, ih, finDegSum_succ, add_lexMul]
    congr 1; rw [lexMul_assoc, lexMul_def (Ordinal.omega0 ^ (k + 1)), ← pow_succ']
/-- Ordinal evaluation of `cnfShift f` is `lexMul (cnfEvalFin f) ω`. -/
theorem cnfEvalFin_cnfShift (f : FiniteDegCNF) :
    cnfEvalFin.{u} (cnfShift f) = lexMul (cnfEvalFin.{u} f) Ordinal.omega0 := by
  rw [cnfEvalFin_eq_finDegSum_cnfDeg f, cnfEvalFin_eq_finDegSum (cnfShift f) (m := cnfDeg f + 1)
    (fun i hi ↦ ?_), finDegSum_cnfShift_succ]
  have h := le_cnfDeg_of_mem_support hi; rw [cnfDeg_cnfShift] at h; split_ifs at h <;> omega

/-- Predecessor-shifted integral candidate `cnfShift (f.update 0 (f 0 - 1)) + single 0 j`. -/
noncomputable def cnfShiftPredAdd (f : FiniteDegCNF) (j : ℕ) : FiniteDegCNF :=
  cnfShift (f.update 0 (f 0 - 1)) + Finsupp.single 0 j
/-- Definitional formula for `cnfShiftPredAdd`. -/
theorem cnfShiftPredAdd_def (f : FiniteDegCNF) (j : ℕ) :
    cnfShiftPredAdd f j = cnfShift (f.update 0 (f 0 - 1)) + Finsupp.single 0 j := by rfl
/-- Constant coefficient of `cnfShiftPredAdd f j` is `j`. -/
@[simp, grind =] theorem cnfShiftPredAdd_apply_zero (f : FiniteDegCNF) (j : ℕ) :
    cnfShiftPredAdd f j 0 = j := by simp [cnfShiftPredAdd_def]
/-- Degree-1 coefficient of `cnfShiftPredAdd f j` is `f 0 - 1`. -/
@[simp, grind =] theorem cnfShiftPredAdd_apply_one (f : FiniteDegCNF) (j : ℕ) :
    cnfShiftPredAdd f j 1 = f 0 - 1 := by simp [cnfShiftPredAdd_def]
/-- Coefficients at indices `k + 2` of `cnfShiftPredAdd f j` equal `f (k + 1)`. -/
@[simp, grind =] theorem cnfShiftPredAdd_apply_succ_succ (f : FiniteDegCNF) (j k : ℕ) :
    cnfShiftPredAdd f j (k + 2) = f (k + 1) := by
  simp [cnfShiftPredAdd_def, Finsupp.update_apply]
/-- When `f 0 = 1`, `cnfShiftPredAdd f j` omits the degree-1 term (`ω`). -/
theorem cnfShiftPredAdd_of_apply_zero_eq_one {f : FiniteDegCNF} (hf : f 0 = 1) (j : ℕ) :
    cnfShiftPredAdd f j = cnfShift (f.erase 0) + Finsupp.single 0 j := by
  rw [cnfShiftPredAdd_def, hf, Nat.sub_self, Finsupp.erase_eq_update_zero]
/-- When `1 < f 0`, `cnfShiftPredAdd f j` has degree-1 term `(f 0 - 1) ω`. -/
theorem cnfShiftPredAdd_of_one_lt_apply_zero (f : FiniteDegCNF) (j : ℕ) :
    cnfShiftPredAdd f j =
      cnfShift (f.erase 0) + Finsupp.single 1 (f 0 - 1) + Finsupp.single 0 j := by
  ext i; rcases i with _ | _ | k <;> simp [cnfShiftPredAdd_def]
/-- `bsd (cnfShiftPredAdd f j) = f` whenever `f 0 ≠ 0` and `0 < j`. -/
theorem bsd_cnfShiftPredAdd {f : FiniteDegCNF} (hf : f 0 ≠ 0) {j : ℕ} (hj : 0 < j) :
    bsd (cnfShiftPredAdd f j) = f := by
  ext k; cases k with
  | zero => rw [bsd_apply_zero, cnfShiftPredAdd_apply_one, cnfShiftPredAdd_apply_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj.ne'), Nat.sub_add_cancel (Nat.pos_of_ne_zero hf)]
  | succ k => rw [bsd_apply_succ, cnfShiftPredAdd_apply_succ_succ]
/-- `cnfShiftPredAdd f j ∈ bsi f` whenever `f 0 ≠ 0` and `0 < j`. -/
theorem cnfShiftPredAdd_mem_bsi {f : FiniteDegCNF} (hf : f 0 ≠ 0) {j : ℕ} (hj : 0 < j) :
    cnfShiftPredAdd f j ∈ bsi f := by rw [mem_bsi_iff]; exact bsd_cnfShiftPredAdd hf hj
/-- `cnfShiftPredAdd f` is injective in `j`. -/
theorem cnfShiftPredAdd_injective_right (f : FiniteDegCNF) :
    Function.Injective (cnfShiftPredAdd f) := fun _ _ h ↦ by simpa using DFunLike.congr_fun h 0

private lemma eq_cnfShift_of_bsd_eq_of_zero {f g : FiniteDegCNF} (h : bsd g = f) (hg0 : g 0 = 0) :
    g = cnfShift f := by
  ext i; rcases i with _ | _ | m
  · simpa using hg0
  · simpa [bsd_apply_zero, hg0] using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h (m + 1)
/-- Whenever `f 0 = 0`, `bsi f` is the singleton `{cnfShift f}` (`\label{BS integrals}` (1)). -/
theorem bsi_eq_singleton_of_apply_zero_eq_zero {f : FiniteDegCNF} (hf : f 0 = 0) :
    bsi f = {cnfShift f} := by
  ext g; rw [mem_bsi_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ eq_cnfShift_of_bsd_eq_of_zero h (by
    by_contra hne; have h0 := DFunLike.congr_fun h 0; simp [bsd_apply_zero, hne, hf] at h0),
    fun h ↦ by simp [h]⟩
/-- `bsi 0 = {0}`. -/
@[simp, grind =] theorem bsi_zero : bsi 0 = {0} := by
  rw [bsi_eq_singleton_of_apply_zero_eq_zero rfl, cnfShift_zero]
/-- Whenever `f 0 ≠ 0`, `bsi f = insert (cnfShift f) {cnfShiftPredAdd f j | j > 0}`
(`\label{BS integrals}` (2)–(3)). -/
theorem bsi_eq_insert_of_apply_zero_ne_zero {f : FiniteDegCNF} (hf : f 0 ≠ 0) :
    bsi f = insert (cnfShift f) {g | ∃ j > 0, g = cnfShiftPredAdd f j} := by
  ext g; rw [mem_bsi_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, by rintro (rfl | ⟨j, hj, rfl⟩) <;> [exact bsd_cnfShift f;
      exact bsd_cnfShiftPredAdd hf hj]⟩
  by_cases hg0 : g 0 = 0
  · exact Or.inl (eq_cnfShift_of_bsd_eq_of_zero h hg0)
  · right; refine ⟨g 0, Nat.pos_of_ne_zero hg0, ?_⟩; ext i; rcases i with _ | _ | m
    · simp
    · have h0 := DFunLike.congr_fun h 0
      rw [bsd_apply_zero, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hg0)] at h0; simp [← h0]
    · simpa using DFunLike.congr_fun h (m + 1)

/-- Unified 3-clause classification of `\partial_F^\star(f)` for any `f : FiniteDegCNF`. -/
theorem bsi_eq_cases (f : FiniteDegCNF) :
    (f 0 = 0 → bsi f = {cnfShift f}) ∧
    (f 0 = 1 → bsi f = insert (cnfShift f) {g | ∃ j > 0, g = cnfShiftPredAdd f j}) ∧
    (1 < f 0 → bsi f = insert (cnfShift f) {g | ∃ j > 0, g = cnfShiftPredAdd f j}) :=
  ⟨bsi_eq_singleton_of_apply_zero_eq_zero,
   fun _ ↦ bsi_eq_insert_of_apply_zero_ne_zero (by omega),
   fun _ ↦ bsi_eq_insert_of_apply_zero_ne_zero (by omega)⟩
/-- Degree-0 case `α = 1`: `bsi (single 0 1) = {ω} ∪ {j | j > 0}` (L664). -/
theorem bsi_single_zero_one : bsi (Finsupp.single 0 1) =
    insert (Finsupp.single 1 1) {g | ∃ j > 0, g = Finsupp.single 0 j} := by
  rw [bsi_eq_insert_of_apply_zero_ne_zero (by simp), cnfShift_single]; congr 2; ext g
  simp only [cnfShiftPredAdd_of_apply_zero_eq_one (by simp : Finsupp.single 0 1 0 = 1)]; simp
/-- Degree-0 case `α = k > 1`: `bsi (single 0 k) = {k ω} ∪ {(k - 1) ω + j | j > 0}` (L664). -/
theorem bsi_single_zero_of_one_lt {k : ℕ} (hk : 1 < k) :
    bsi (Finsupp.single 0 k) = insert (Finsupp.single 1 k)
      {g | ∃ j > 0, g = Finsupp.single 1 (k - 1) + Finsupp.single 0 j} := by
  rw [bsi_eq_insert_of_apply_zero_ne_zero (by simp [Nat.ne_of_gt (Nat.zero_lt_of_lt hk)]),
    cnfShift_single]
  congr 2; ext g; simp only [cnfShiftPredAdd_of_one_lt_apply_zero]; simp

/-- Antiderivative / preimage set of `α : FiniteDegOrd` under `bsdDagger`. -/
noncomputable def bsiOrd (α : FiniteDegOrd.{u}) : Set FiniteDegOrd.{u} := {β | bsdDagger β = α}
/-- Definitional formula for `bsiOrd`. -/
theorem bsiOrd_def (α : FiniteDegOrd.{u}) : bsiOrd α = {β | bsdDagger β = α} := by rfl
/-- Membership in `bsiOrd α` via `phi` and `bsi`. -/
@[simp, grind =] theorem mem_bsiOrd_iff {α β : FiniteDegOrd.{u}} :
    β ∈ bsiOrd α ↔ phi β ∈ bsi (phi α) := by
  rw [bsiOrd_def, Set.mem_ofPred_eq, mem_bsi_iff, ← phi_bsdDagger, phi_injective.eq_iff]

private lemma bsiOrd_phiInv_insert {f : FiniteDegCNF} (hf : f 0 ≠ 0) (g : ℕ → FiniteDegCNF)
    (hg : ∀ j > 0, cnfShiftPredAdd f j = g j) :
    bsiOrd (phiInv.{u} f) = insert (phiInv.{u} (cnfShift f))
      {β | ∃ j > 0, β = phiInv.{u} (g j)} := by
  ext β; rw [mem_bsiOrd_iff, phi_phiInv, bsi_eq_insert_of_apply_zero_ne_zero hf,
    Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact or_congr ⟨fun h ↦ phi_injective (by simpa using h), fun h ↦ by simp [h]⟩
    ⟨fun ⟨j, hj, hjeq⟩ ↦ ⟨j, hj, phi_injective (by simpa [hg j hj] using hjeq)⟩,
     fun ⟨j, hj, hjeq⟩ ↦ ⟨j, hj, by subst hjeq; simp [hg j hj]⟩⟩
/-- Ordinal-carrier form of `\label{BS integrals}` via `phiInv`. -/
theorem phiInv_bsi_eq_cases (f : FiniteDegCNF) :
    (f 0 = 0 → bsiOrd (phiInv.{u} f) = {phiInv.{u} (cnfShift f)}) ∧
    (f 0 = 1 → bsiOrd (phiInv.{u} f) = insert (phiInv.{u} (cnfShift f))
      {β | ∃ j > 0, β = phiInv.{u} (cnfShift (f.erase 0) + Finsupp.single 0 j)}) ∧
    (1 < f 0 → bsiOrd (phiInv.{u} f) = insert (phiInv.{u} (cnfShift f))
      {β | ∃ j > 0, β = phiInv.{u}
        (cnfShift (f.erase 0) + Finsupp.single 1 (f 0 - 1) + Finsupp.single 0 j)}) := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ bsiOrd_phiInv_insert (by omega) _
      (fun j _ ↦ cnfShiftPredAdd_of_apply_zero_eq_one h1 j),
    fun _ ↦ bsiOrd_phiInv_insert (by omega) _ (fun j _ ↦ cnfShiftPredAdd_of_one_lt_apply_zero f j)⟩
  ext β; rw [mem_bsiOrd_iff, phi_phiInv, bsi_eq_singleton_of_apply_zero_eq_zero h0,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ phi_injective (by simpa using h), fun h ↦ by simp [h]⟩

end FiniteCondensationIntegrals

section LimitInverseAndErratumFour

/-- Predicate stating `f : FiniteDegCNF` has zero constant term (`f 0 = 0`). -/
def IsLimitCNF (f : FiniteDegCNF) : Prop := f 0 = 0
/-- Definitional formula for `IsLimitCNF`. -/
theorem isLimitCNF_def (f : FiniteDegCNF) : IsLimitCNF f = (f 0 = 0) := by rfl
/-- Characterization of `IsLimitCNF f` as `f 0 = 0`. -/
@[simp, grind =] theorem isLimitCNF_iff {f : FiniteDegCNF} : IsLimitCNF f ↔ f 0 = 0 := Iff.rfl
/-- Predicate stating `f : FiniteDegCNF` represents a positive limit ordinal (`f ≠ 0 ∧ f 0 = 0`). -/
def IsPosLimitCNF (f : FiniteDegCNF) : Prop := f ≠ 0 ∧ f 0 = 0
/-- Definitional formula for `IsPosLimitCNF`. -/
theorem isPosLimitCNF_def (f : FiniteDegCNF) : IsPosLimitCNF f = (f ≠ 0 ∧ f 0 = 0) := by rfl
/-- Characterization of `IsPosLimitCNF f` as `f ≠ 0 ∧ f 0 = 0`. -/
@[simp, grind =] theorem isPosLimitCNF_iff {f : FiniteDegCNF} :
    IsPosLimitCNF f ↔ f ≠ 0 ∧ f 0 = 0 := Iff.rfl

private lemma cnfEval_erase_zero_add (β : Ordinal.{u}) (k : ℕ) :
    Ordinal.cnfEval ((Ordinal.cnfCoeff β).erase 0 + Finsupp.single 0 k) =
      Ordinal.cnfEval ((Ordinal.cnfCoeff β).erase 0) + (k : Ordinal.{u}) := by
  rw [Ordinal.cnfEval_add, Ordinal.cnfEval_single, Ordinal.opow_zero, one_mul]
  intro e₁ _ e₂ he₂; rw [Finset.mem_singleton.mp (Finsupp.support_single_subset he₂)]; exact bot_le
private lemma ordinal_eq_erase_zero_add_cnfCoeff_zero (β : Ordinal.{u}) :
    β = Ordinal.cnfEval ((Ordinal.cnfCoeff β).erase 0) + (Ordinal.cnfCoeff β 0 : Ordinal.{u}) := by
  rw [← cnfEval_erase_zero_add, add_comm, Finsupp.single_add_erase, Ordinal.cnfEval_cnfCoeff]
private lemma cnfCoeff_succ_zero (γ : Ordinal.{u}) :
    Ordinal.cnfCoeff (Order.succ γ) 0 = Ordinal.cnfCoeff γ 0 + 1 := by
  have hsucc : Order.succ γ = Ordinal.cnfEval ((Ordinal.cnfCoeff γ).erase 0 +
      Finsupp.single 0 (Ordinal.cnfCoeff γ 0 + 1)) := by
    rw [Order.succ_eq_add_one, cnfEval_erase_zero_add, Nat.cast_add, Nat.cast_one, ← add_assoc,
      ← ordinal_eq_erase_zero_add_cnfCoeff_zero γ]
  rw [hsucc, Ordinal.cnfCoeff_cnfEval]; simp

/-- `IsLimitCNF (phi α)` holds iff `α.1 = 0` or `Order.IsSuccLimit α.1`. -/
theorem isLimitCNF_phi_iff (α : FiniteDegOrd.{u}) :
    IsLimitCNF (phi α) ↔ α.1 = 0 ∨ Order.IsSuccLimit α.1 := by
  rw [isLimitCNF_iff, phi_apply, Nat.cast_zero]; constructor
  · intro h0; rcases Ordinal.zero_or_succ_or_isSuccLimit α.1 with h | ⟨γ, hγ⟩ | hlim
    · exact Or.inl h
    · exfalso; rw [← hγ, cnfCoeff_succ_zero] at h0; exact Nat.succ_ne_zero _ h0
    · exact Or.inr hlim
  · rintro (h0 | hlim)
    · simp [h0]
    · by_contra hne; obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hsucc : α.1 = Order.succ
          (Ordinal.cnfEval ((Ordinal.cnfCoeff α.1).erase 0) + (m : Ordinal.{u})) := by
        rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_one, ← Nat.cast_add,
          ← Nat.succ_eq_add_one, ← hm]; exact ordinal_eq_erase_zero_add_cnfCoeff_zero α.1
      exact Order.not_isSuccLimit_succ _ (hsucc ▸ hlim)

/-- `IsPosLimitCNF (phi α)` holds iff `Order.IsSuccLimit α.1`. -/
theorem isPosLimitCNF_phi_iff (α : FiniteDegOrd.{u}) :
    IsPosLimitCNF (phi α) ↔ Order.IsSuccLimit α.1 := by
  rw [isPosLimitCNF_iff, ← isLimitCNF_iff, isLimitCNF_phi_iff, ne_eq, phi_eq_zero_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hlim ↦ ⟨hlim.ne_zero, Or.inr hlim⟩⟩

/-- Canonical single-valued limit antiderivative `bsiLimit f := cnfShift f`. -/
noncomputable def bsiLimit (f : FiniteDegCNF) : FiniteDegCNF := cnfShift f
/-- Definitional formula for `bsiLimit`. -/
theorem bsiLimit_def (f : FiniteDegCNF) : bsiLimit f = cnfShift f := by rfl
/-- `bsiLimit f 0 = 0`. -/
@[simp, grind =] theorem bsiLimit_apply_zero (f : FiniteDegCNF) : bsiLimit f 0 = 0 :=
  cnfShift_apply_zero f
/-- `bsiLimit f (j + 1) = f j`. -/
@[simp, grind =] theorem bsiLimit_apply_succ (f : FiniteDegCNF) (j : ℕ) :
    bsiLimit f (j + 1) = f j := cnfShift_apply_succ f j
/-- On limit (and zero) CNFs `IsLimitCNF f`, `bsi f` is the singleton `{bsiLimit f}`. -/
theorem bsi_eq_singleton_of_isLimitCNF {f : FiniteDegCNF} (hf : IsLimitCNF f) :
    bsi f = {bsiLimit f} := bsi_eq_singleton_of_apply_zero_eq_zero hf
/-- Erratum 4 (`\label{bsi as an inverse}`, L686–688): `bsd` does not preserve limit CNFs
(witness `ω^2 + ω ↦ ω + 1`). -/
theorem erratum_bsd_not_closed_on_limits :
    ∃ f : FiniteDegCNF, f ≠ 0 ∧ f 0 = 0 ∧ (bsd f) 0 ≠ 0 := by
  refine ⟨Finsupp.single 2 1 + Finsupp.single 1 1, ?_, by simp, by simp⟩
  intro h0; have h2 := DFunLike.congr_fun h0 2; simp at h2
/-- Erratum 4 (`\label{bsi as an inverse}`, L686–688): for `f = ω^2 + ω`, `bsi (bsd f)` is
infinite (contains `f` and `single 2 1 + single 0 j` for every `j > 0`). -/
theorem erratum_bsi_bsd_not_singleton_on_limit :
    IsPosLimitCNF (Finsupp.single 2 1 + Finsupp.single 1 1) ∧
    cnfDeg (Finsupp.single 2 1 + Finsupp.single 1 1) = 2 ∧
    (Finsupp.single 2 1 + Finsupp.single 1 1) ∈
      bsi (bsd (Finsupp.single 2 1 + Finsupp.single 1 1)) ∧
    (∀ j > 0, (Finsupp.single 2 1 + Finsupp.single 0 j) ∈
      bsi (bsd (Finsupp.single 2 1 + Finsupp.single 1 1))) ∧
    (bsi (bsd (Finsupp.single 2 1 + Finsupp.single 1 1))).Infinite := by
  let f : FiniteDegCNF := Finsupp.single 2 1 + Finsupp.single 1 1
  have hf_ne : f ≠ 0 := fun h0 ↦ by have h2 := DFunLike.congr_fun h0 2; simp [f] at h2
  have hdeg : cnfDeg f = 2 := le_antisymm
    (cnfDeg_le_iff.mpr fun i hi ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2 <;>
        [rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)];
         (rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; omega)])
    (le_cnfDeg_of_mem_support (Finsupp.mem_support_iff.mpr (by simp [f])))
  have hmem : ∀ j > 0, (Finsupp.single 2 1 + Finsupp.single 0 j) ∈ bsi (bsd f) := fun j hj ↦ by
    rw [mem_bsi_iff]; ext k; rcases k with _ | _ | m <;> simp [f, hj.ne']
  refine ⟨⟨hf_ne, by simp⟩, hdeg, by rw [mem_bsi_iff], hmem, Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ Finsupp.single 2 1 + Finsupp.single 0 (n + 1))
    (fun _ _ hab ↦ by simpa using DFunLike.congr_fun hab 0) (fun n ↦ hmem (n + 1) (Nat.succ_pos n))⟩

/-- `bsiLimit` is a right inverse to `bsd` mapping into `{f | IsLimitCNF f}`. -/
theorem bsd_bsiLimit (f : FiniteDegCNF) :
    bsd (bsiLimit f) = f ∧ (bsiLimit f) 0 = 0 := ⟨bsd_cnfShift f, bsiLimit_apply_zero f⟩
/-- Left inverse property on limit CNFs: `bsiLimit (bsd f) = f` whenever `f 0 = 0`. -/
theorem bsiLimit_bsd_of_isLimitCNF {f : FiniteDegCNF} (hf : f 0 = 0) :
    bsiLimit (bsd f) = f := by
  ext j; rcases j with _ | _ | m <;> simp [hf]
/-- Sharp repaired injectivity: `bsd` is injective on `{f : FiniteDegCNF | f 0 = 0}`. -/
theorem bsd_injOn_isLimitCNF : Set.InjOn bsd {f : FiniteDegCNF | f 0 = 0} :=
  fun _ hf₁ _ hf₂ heq ↦ by
    rw [← bsiLimit_bsd_of_isLimitCNF hf₁, ← bsiLimit_bsd_of_isLimitCNF hf₂, heq]
/-- Sharp repaired bijection `{f : FiniteDegCNF // IsLimitCNF f} ≃ FiniteDegCNF`. -/
noncomputable def bsdLimitEquiv : {f : FiniteDegCNF // IsLimitCNF f} ≃ FiniteDegCNF where
  toFun f := bsd f.1; invFun f := ⟨bsiLimit f, bsiLimit_apply_zero f⟩
  left_inv f := Subtype.ext (bsiLimit_bsd_of_isLimitCNF f.2); right_inv f := bsd_cnfShift f
/-- Forward evaluation of `bsdLimitEquiv`. -/
@[simp, grind =] theorem bsdLimitEquiv_apply (f : {f : FiniteDegCNF // IsLimitCNF f}) :
    bsdLimitEquiv f = bsd f.1 := by rfl
/-- Inverse evaluation of `bsdLimitEquiv`. -/
@[simp, grind =] theorem bsdLimitEquiv_symm_apply (f : FiniteDegCNF) :
    (bsdLimitEquiv.symm f : FiniteDegCNF) = bsiLimit f := by rfl

/-- Sharp criterion for `bsi (bsd f)` to be a singleton on limit CNFs:
`(∃! g, g ∈ bsi (bsd f)) ↔ f 1 = 0`, and equivalently `bsi (bsd f) = {f}`. -/
theorem bsi_bsd_eq_singleton_iff {f : FiniteDegCNF} (hf : f 0 = 0) :
    (∃! g, g ∈ bsi (bsd f)) ↔ f 1 = 0 := by
  refine ⟨fun ⟨g, _, huniq⟩ ↦ ?_, fun h1 ↦ ⟨f, by dsimp only; rw [mem_bsi_iff], fun g hg ↦ ?_⟩⟩
  · by_contra h1; have hbsd0 : bsd f 0 ≠ 0 := by simp [bsd_apply_zero, hf, h1]
    have h12 := (huniq _ (cnfShiftPredAdd_mem_bsi hbsd0 Nat.zero_lt_one)).trans
      (huniq _ (cnfShiftPredAdd_mem_bsi hbsd0 Nat.zero_lt_two)).symm
    exact absurd (DFunLike.congr_fun h12 0) (by simp)
  · rw [bsi_eq_singleton_of_apply_zero_eq_zero (by simp [bsd_apply_zero, hf, h1]),
      Set.mem_singleton_iff, ← bsiLimit_def, bsiLimit_bsd_of_isLimitCNF hf] at hg; exact hg
/-- On limit CNFs `f 0 = 0`, `bsi (bsd f) = {f}` iff `f 1 = 0`. -/
theorem bsi_bsd_eq_self_singleton_iff {f : FiniteDegCNF} (hf : f 0 = 0) :
    bsi (bsd f) = {f} ↔ f 1 = 0 :=
  ⟨fun heq ↦ (bsi_bsd_eq_singleton_iff hf).mp ⟨f, by simp, fun g hg ↦ by simpa [heq] using hg⟩,
   fun h1 ↦ by rw [bsi_eq_singleton_of_apply_zero_eq_zero (by simp [bsd_apply_zero, hf, h1]),
     ← bsiLimit_def, bsiLimit_bsd_of_isLimitCNF hf]⟩
/-- On limit CNFs `f 0 = 0`, `bsi (bsd f)` is infinite iff `f 1 ≠ 0`. -/
theorem bsi_bsd_infinite_iff {f : FiniteDegCNF} (hf : f 0 = 0) :
    (bsi (bsd f)).Infinite ↔ f 1 ≠ 0 := by
  refine ⟨fun hinf h1 ↦ ?_, fun h1 ↦ Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ cnfShiftPredAdd (bsd f) (n + 1))
      (fun _ _ hab ↦ Nat.succ_inj.mp (cnfShiftPredAdd_injective_right (bsd f) hab))
      (fun n ↦ cnfShiftPredAdd_mem_bsi (by simp [bsd_apply_zero, hf, h1]) (Nat.succ_pos n))⟩
  rw [(bsi_bsd_eq_self_singleton_iff hf).mpr h1] at hinf; exact hinf (Set.finite_singleton f)
/-- `bsiLimit` is not surjective onto `{f | IsLimitCNF f}`: `ω` (`single 1 1`) is omitted. -/
theorem bsiLimit_not_surjective_on_isLimitCNF :
    ∃ f : FiniteDegCNF, IsPosLimitCNF f ∧ ∀ g : FiniteDegCNF, IsLimitCNF g → bsiLimit g ≠ f := by
  refine ⟨Finsupp.single 1 1, ⟨by simp, by simp⟩, fun g hg heq ↦ ?_⟩
  have h1 := DFunLike.congr_fun heq 1; rw [isLimitCNF_iff] at hg; simp [hg] at h1

end LimitInverseAndErratumFour

end Papers.arxiv_2505_01936
