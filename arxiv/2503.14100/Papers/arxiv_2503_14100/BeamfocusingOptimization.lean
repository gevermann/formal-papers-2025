module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangjun Ma, Ali Arshad Nasir, Daniel
   Benevides da Costa, "Beamfocusing and Power Allocation for AN-Based PLS in Multiuser XL-MIMO
   with Multiple Eavesdroppers", arXiv:2503.14100 (v1), https://arxiv.org/abs/2503.14100v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14100.SCABounds

/-!
# Beamfocusing Matrix Optimization via Successive Convex Approximation

This module formalizes the beamfocusing matrix optimization subproblem of Section III-A of
`arXiv:2503.14100v1`: Problem $\mathcal{P}_1$ (fixed-$\epsilon$ slice of $\mathcal{P}_0$), the
specialized legitimate-user and eavesdropper successive convex approximation (SCA) surrogates
$f_1^{(t)}$ and $f_2^{(t)}$, the surrogate max-min problem $\mathcal{P}_2$, its convex epigraph
reformulation $\mathcal{P}_3$, compactness-based existence of optimal solutions to $\mathcal{P}_1$,
$\mathcal{P}_2$, and $\mathcal{P}_3$, canonical Mathlib `ConcaveOn`/`ConvexOn`/`Convex`
certifications, and unconditional monotonic SCA objective ascent under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_14100.IsOptimalP1`, `Papers.arxiv_2503_14100.IsOptimalP0.isOptimalP1`,
  `Papers.arxiv_2503_14100.exists_isOptimalP1`: fixed-$\epsilon$ beamfocusing subproblem
  $\mathcal{P}_1$, reduction from $\mathcal{P}_0$, and existence of global maximizers.
* `Papers.arxiv_2503_14100.beamfocusingSurrogateF1`,
  `Papers.arxiv_2503_14100.beamfocusingSurrogateF2`: specialized SCA surrogates for LUE and
  EUE spectral efficiencies, with tangent tightness, global bounding theorems, and canonical
  `concaveOn_beamfocusingSurrogateF1` / `convexOn_beamfocusingSurrogateF2`.
* `Papers.arxiv_2503_14100.scaPairSurrogate`, `Papers.arxiv_2503_14100.minScaSurrogate`,
  `Papers.arxiv_2503_14100.IsOptimalP2`, `Papers.arxiv_2503_14100.exists_isOptimalP2`:
  surrogate max-min problem $\mathcal{P}_2$, `concaveOn_minScaSurrogate`, and existence of
  maximizers.
* `Papers.arxiv_2503_14100.IsFeasibleP3`, `Papers.arxiv_2503_14100.IsOptimalP3`,
  `Papers.arxiv_2503_14100.isOptimalP3_iff_isOptimalP2`,
  `Papers.arxiv_2503_14100.convex_isFeasibleP3`,
  `Papers.arxiv_2503_14100.exists_isOptimalP3`,
  `Papers.arxiv_2503_14100.IsOptimalP3.minSecrecyRate_mono`: convex epigraph problem
  $\mathcal{P}_3$, exact equivalence with $\mathcal{P}_2$, existence of solutions, and
  unconditional monotonic ascent of `minSecrecyRate`.

## Source correspondence

* Beamfocusing subproblem $\mathcal{P}_1$: Section III-A, Eq. (9), `journal.tex`, lines 285–292.
* Surrogate max-min beamfocusing problem $\mathcal{P}_2$ and specialized surrogates: Section III-A,
  Eqs. (11)–(13), `journal.tex`, lines 315–340.
* Epigraph reformulation $\mathcal{P}_3$: Section III-A, Eq. (14), `journal.tex`, lines 371–382.

## Formalization Notes

None in the declarations of this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14100

open scoped Matrix ComplexConjugate

/-! ### Problem P1: Fixed-Power-Allocation Beamfocusing Subproblem -/

/-- Optimality predicate for Problem $\mathcal{P}_1$ at a fixed power allocation factor $\epsilon$:
the beamfocusing matrix $\mathbf{W}^\star$ satisfies $\|\mathbf{W}^\star\|_{\mathrm{F}}^2 \le K$
and maximizes $\min_{k, e} S_{e,k}(\mathbf{W}, \epsilon)$ over all feasible beamfocusing matrices
$\mathbf{W}$. -/
def IsOptimalP1 {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (eps : ℝ)
    (Wstar : Matrix (Fin Nb) (Fin K) ℂ) : Prop :=
  IsFeasibleBeamfocusing Wstar ∧
    ∀ W : Matrix (Fin Nb) (Fin K) ℂ,
      IsFeasibleBeamfocusing W →
        minSecrecyRate Hb He V Pb sigmaSq W eps ≤
          minSecrecyRate Hb He V Pb sigmaSq Wstar eps

@[simp, grind =] theorem isOptimalP1_iff {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (eps : ℝ)
    (Wstar : Matrix (Fin Nb) (Fin K) ℂ) :
    IsOptimalP1 Hb He V Pb sigmaSq eps Wstar ↔
      IsFeasibleBeamfocusing Wstar ∧
        ∀ W : Matrix (Fin Nb) (Fin K) ℂ,
          IsFeasibleBeamfocusing W →
            minSecrecyRate Hb He V Pb sigmaSq W eps ≤
              minSecrecyRate Hb He V Pb sigmaSq Wstar eps := Iff.rfl

/-- Fixing $\epsilon = \epsilon^\star$ in a globally optimal solution $(\mathbf{W}^\star,
\epsilon^\star)$ of Problem $\mathcal{P}_0$ yields an optimal beamfocusing matrix $\mathbf{W}^\star$
for Problem $\mathcal{P}_1$. -/
theorem IsOptimalP0.isOptimalP1 {Nb K E : ℕ} [NeZero K] [NeZero E]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {Wstar : Matrix (Fin Nb) (Fin K) ℂ} {epsStar : ℝ}
    (hopt : IsOptimalP0 Hb He V Pb sigmaSq Wstar epsStar) :
    IsOptimalP1 Hb He V Pb sigmaSq epsStar Wstar :=
  ⟨hopt.1.1, fun W hW ↦ hopt.2 W epsStar ⟨hW, hopt.1.2⟩⟩

/-- Any two optimal beamfocusing matrices for Problem $\mathcal{P}_1$ achieve the same worst-case
secrecy rate. -/
theorem IsOptimalP1.minSecrecyRate_eq {Nb K E : ℕ} [NeZero K] [NeZero E]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq eps : ℝ}
    {W1 W2 : Matrix (Fin Nb) (Fin K) ℂ}
    (h1 : IsOptimalP1 Hb He V Pb sigmaSq eps W1)
    (h2 : IsOptimalP1 Hb He V Pb sigmaSq eps W2) :
    minSecrecyRate Hb He V Pb sigmaSq W1 eps =
      minSecrecyRate Hb He V Pb sigmaSq W2 eps :=
  le_antisymm (h2.2 W1 h1.1) (h1.2 W2 h2.1)

/-- Existence of a globally optimal beamfocusing matrix for Problem $\mathcal{P}_1$ via compactness
of the Frobenius power ball $\mathcal{C}_1$ and continuity of `minSecrecyRate`. -/
theorem exists_isOptimalP1 {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    ∃ Wstar : Matrix (Fin Nb) (Fin K) ℂ,
      IsOptimalP1 Hb He V Pb sigmaSq eps Wstar := by
  have hcomp := isCompact_isFeasibleBeamfocusing Nb K
  have hne : {W : Matrix (Fin Nb) (Fin K) ℂ | IsFeasibleBeamfocusing W}.Nonempty :=
    ⟨0, isFeasibleBeamfocusing_zero Nb K⟩
  obtain ⟨Wstar, hWstar, hmax⟩ := hcomp.exists_isMaxOn hne
    (continuous_minSecrecyRate Hb He V heps0 heps1 hPb hsigma).continuousOn
  exact ⟨Wstar, hWstar, fun W hW ↦ hmax hW⟩

/-! ### Specialized Beamfocusing Surrogates for Legitimate Users and Eavesdroppers -/

/-- Specialized SCA concave lower-bound surrogate
$f_1^{(t)}(\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k,
\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k)$ for the achievable spectral efficiency
$R_{k,k}(\mathbf{W}, \epsilon)$ of legitimate user $k$ around the iterate $\mathbf{W}^{(t)}$. -/
noncomputable def beamfocusingSurrogateF1 {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (k : Fin K) : ℝ :=
  let hk : Fin Nb → ℂ := fun m ↦ Hb m k
  let sigSq := effectiveNoiseVar false eps Pb K hk V sigmaSq
  lueRate Hb V Pb sigmaSq Wt eps k
    - (signalGainSq hk Wt k + sigSq) / (interfererPower hk Wt k + sigSq)
    + sigSq / (totalPrecodedPower hk Wt + sigSq)
    + 2 * (star (channelInner hk (fun m ↦ Wt m k)) *
        channelInner hk (fun m ↦ W m k)).re / (interfererPower hk Wt k + sigSq)
    - signalGainSq hk Wt k * totalPrecodedPower hk W /
        ((totalPrecodedPower hk Wt + sigSq) * (interfererPower hk Wt k + sigSq))

/-- Specialized SCA convex upper-bound surrogate
$f_2^{(t)}(\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k,
\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k)$ for the wiretap spectral efficiency
$R_{e,k}(\mathbf{W}, \epsilon)$ of eavesdropper $e$ decoding legitimate user $k$'s stream around
the iterate $\mathbf{W}^{(t)}$. -/
noncomputable def beamfocusingSurrogateF2 {Nb K E : ℕ}
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ)
    (e : Fin E) (k : Fin K) : ℝ :=
  let he : Fin Nb → ℂ := fun m ↦ He m e
  let sigSq := effectiveNoiseVar true eps Pb K he V sigmaSq
  eveRate He V Pb sigmaSq Wt eps e k
    + interfererPower he Wt k / sigSq
    - signalGainSq he Wt k * sigSq /
        ((totalPrecodedPower he Wt + sigSq) * (interfererPower he Wt k + sigSq))
    + totalPrecodedPower he W / (totalPrecodedPower he Wt + sigSq)
    - 2 * (∑ j ∈ Finset.univ.erase k,
        (star (channelInner he (fun m ↦ Wt m j)) *
          channelInner he (fun m ↦ W m j)).re) / sigSq
    + interfererPower he Wt k * interfererPower he W k /
        ((interfererPower he Wt k + sigSq) * sigSq)

theorem beamfocusingSurrogateF1_def {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (k : Fin K) :
    beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt W eps k =
      let hk : Fin Nb → ℂ := fun m ↦ Hb m k
      let sigSq := effectiveNoiseVar false eps Pb K hk V sigmaSq
      lueRate Hb V Pb sigmaSq Wt eps k
        - (signalGainSq hk Wt k + sigSq) / (interfererPower hk Wt k + sigSq)
        + sigSq / (totalPrecodedPower hk Wt + sigSq)
        + 2 * (star (channelInner hk (fun m ↦ Wt m k)) *
            channelInner hk (fun m ↦ W m k)).re / (interfererPower hk Wt k + sigSq)
        - signalGainSq hk Wt k * totalPrecodedPower hk W /
            ((totalPrecodedPower hk Wt + sigSq) * (interfererPower hk Wt k + sigSq)) := rfl

theorem beamfocusingSurrogateF2_def {Nb K E : ℕ}
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ)
    (e : Fin E) (k : Fin K) :
    beamfocusingSurrogateF2 He V Pb sigmaSq Wt W eps e k =
      let he : Fin Nb → ℂ := fun m ↦ He m e
      let sigSq := effectiveNoiseVar true eps Pb K he V sigmaSq
      eveRate He V Pb sigmaSq Wt eps e k
        + interfererPower he Wt k / sigSq
        - signalGainSq he Wt k * sigSq /
            ((totalPrecodedPower he Wt + sigSq) * (interfererPower he Wt k + sigSq))
        + totalPrecodedPower he W / (totalPrecodedPower he Wt + sigSq)
        - 2 * (∑ j ∈ Finset.univ.erase k,
            (star (channelInner he (fun m ↦ Wt m j)) *
              channelInner he (fun m ↦ W m j)).re) / sigSq
        + interfererPower he Wt k * interfererPower he W k /
            ((interfererPower he Wt k + sigSq) * sigSq) := rfl

/-- One-element desired-signal row vector $\mathbf{g}_1 = \mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}
\mathbf{w}_k \in \mathbb{C}^{1 \times 1}$. -/
def signalRowVec {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) : Fin 1 → ℂ :=
  fun _ ↦ channelInner hu (fun m ↦ W m k)

/-- Multiuser-interference row vector $\mathbf{g}_2 = \mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}
\mathbf{W}_k$ represented on `Fin K` with the $k$-th entry zeroed out. -/
def interfRowVec {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) : Fin K → ℂ :=
  fun j ↦ if j = k then 0 else channelInner hu (fun m ↦ W m j)

@[simp, grind =] theorem vecNormSq_signalRowVec {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    vecNormSq (signalRowVec hu W k) = signalGainSq hu W k := by
  rw [vecNormSq_def, signalGainSq_def]
  simp [signalRowVec]

@[simp, grind =] theorem vecNormSq_interfRowVec {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    vecNormSq (interfRowVec hu W k) = interfererPower hu W k := by
  rw [vecNormSq_def, interfererPower_def]
  unfold interfRowVec
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, norm_zero, ne_eq, two_ne_zero, not_false_eq_true, zero_pow, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  simp [hjk]

@[simp, grind =] theorem channelInner_signalRowVec {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    channelInner (signalRowVec hu Wt k) (signalRowVec hu W k) =
      star (channelInner hu (fun m ↦ Wt m k)) * channelInner hu (fun m ↦ W m k) := by
  rw [channelInner_def (signalRowVec hu Wt k)]
  simp [signalRowVec]

@[simp, grind =] theorem channelInner_interfRowVec_re {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    (channelInner (interfRowVec hu Wt k) (interfRowVec hu W k)).re =
      ∑ j ∈ Finset.univ.erase k,
        (star (channelInner hu (fun m ↦ Wt m j)) * channelInner hu (fun m ↦ W m j)).re := by
  rw [channelInner_def (interfRowVec hu Wt k), Complex.re_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [interfRowVec, ↓reduceIte, star_zero, zero_mul, Complex.zero_re, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  simp [hjk]

/-- The specialized legitimate-user surrogate `beamfocusingSurrogateF1` is an exact instance of
`scaLowerBoundF1` applied to `signalRowVec` and `interfRowVec`. -/
theorem beamfocusingSurrogateF1_eq_scaLowerBoundF1 {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (k : Fin K) :
    beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt W eps k =
      scaLowerBoundF1
        (signalRowVec (fun m ↦ Hb m k) Wt k)
        (interfRowVec (fun m ↦ Hb m k) Wt k)
        (effectiveNoiseVar false eps Pb K (fun m ↦ Hb m k) V sigmaSq)
        (signalRowVec (fun m ↦ Hb m k) W k)
        (interfRowVec (fun m ↦ Hb m k) W k) := by
  rw [beamfocusingSurrogateF1_def, scaLowerBoundF1_def]
  dsimp only
  rw [lueRate_def, spectralEfficiency_def]
  simp only [vecNormSq_signalRowVec, vecNormSq_interfRowVec, channelInner_signalRowVec,
    signalGainSq_add_interfererPower]

/-- The specialized eavesdropper surrogate `beamfocusingSurrogateF2` is an exact instance of
`scaUpperBoundF2` applied to `signalRowVec` and `interfRowVec`. -/
theorem beamfocusingSurrogateF2_eq_scaUpperBoundF2 {Nb K E : ℕ}
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ)
    (e : Fin E) (k : Fin K) :
    beamfocusingSurrogateF2 He V Pb sigmaSq Wt W eps e k =
      scaUpperBoundF2
        (signalRowVec (fun m ↦ He m e) Wt k)
        (interfRowVec (fun m ↦ He m e) Wt k)
        (effectiveNoiseVar true eps Pb K (fun m ↦ He m e) V sigmaSq)
        (signalRowVec (fun m ↦ He m e) W k)
        (interfRowVec (fun m ↦ He m e) W k) := by
  rw [beamfocusingSurrogateF2_def, scaUpperBoundF2_def]
  dsimp only
  rw [eveRate_def, spectralEfficiency_def]
  simp only [vecNormSq_signalRowVec, vecNormSq_interfRowVec, channelInner_interfRowVec_re,
    signalGainSq_add_interfererPower]

/-- Tangent tightness of `beamfocusingSurrogateF1` at $\mathbf{W} = \mathbf{W}^{(t)}$. -/
theorem beamfocusingSurrogateF1_self {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    {Pb sigmaSq : ℝ} (Wt : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt Wt eps k =
      lueRate Hb V Pb sigmaSq Wt eps k := by
  rw [beamfocusingSurrogateF1_eq_scaLowerBoundF1,
    scaLowerBoundF1_self _ _
      (effectiveNoiseVar_pos false (fun m ↦ Hb m k) V heps0 heps1 hPb hK hsigma),
    logSINR_def, lueRate_def, spectralEfficiency_def]
  simp

/-- Tangent tightness of `beamfocusingSurrogateF2` at $\mathbf{W} = \mathbf{W}^{(t)}$. -/
theorem beamfocusingSurrogateF2_self {Nb K E : ℕ}
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    {Pb sigmaSq : ℝ} (Wt : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    beamfocusingSurrogateF2 He V Pb sigmaSq Wt Wt eps e k =
      eveRate He V Pb sigmaSq Wt eps e k := by
  rw [beamfocusingSurrogateF2_eq_scaUpperBoundF2,
    scaUpperBoundF2_self _ _
      (effectiveNoiseVar_pos true (fun m ↦ He m e) V heps0 heps1 hPb hK hsigma),
    logSINR_def, eveRate_def, spectralEfficiency_def]
  simp

/-- The legitimate-user SCA surrogate `beamfocusingSurrogateF1` globally lower-bounds the true
legitimate-user achievable spectral efficiency `lueRate`. -/
theorem beamfocusingSurrogateF1_le_lueRate {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    {Pb sigmaSq : ℝ} (Wt W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt W eps k ≤
      lueRate Hb V Pb sigmaSq W eps k := by
  rw [beamfocusingSurrogateF1_eq_scaLowerBoundF1]
  have hle := scaLowerBoundF1_le_logSINR
    (signalRowVec (fun m ↦ Hb m k) Wt k)
    (interfRowVec (fun m ↦ Hb m k) Wt k)
    (signalRowVec (fun m ↦ Hb m k) W k)
    (interfRowVec (fun m ↦ Hb m k) W k)
    (effectiveNoiseVar_pos false (fun m ↦ Hb m k) V heps0 heps1 hPb hK hsigma)
  simpa [logSINR_def, lueRate_def, spectralEfficiency_def] using hle

/-- The eavesdropper SCA surrogate `beamfocusingSurrogateF2` globally upper-bounds the true wiretap
spectral efficiency `eveRate`. -/
theorem eveRate_le_beamfocusingSurrogateF2 {Nb K E : ℕ}
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    {Pb sigmaSq : ℝ} (Wt W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    eveRate He V Pb sigmaSq W eps e k ≤
      beamfocusingSurrogateF2 He V Pb sigmaSq Wt W eps e k := by
  rw [beamfocusingSurrogateF2_eq_scaUpperBoundF2]
  have hle := logSINR_le_scaUpperBoundF2
    (signalRowVec (fun m ↦ He m e) Wt k)
    (interfRowVec (fun m ↦ He m e) Wt k)
    (signalRowVec (fun m ↦ He m e) W k)
    (interfRowVec (fun m ↦ He m e) W k)
    (effectiveNoiseVar_pos true (fun m ↦ He m e) V heps0 heps1 hPb hK hsigma)
  simpa [logSINR_def, eveRate_def, spectralEfficiency_def] using hle

private theorem channelInner_smul_add {Nb : ℕ} (hu u v : Fin Nb → ℂ) (a b : ℝ) :
    channelInner hu (fun m ↦ (a : ℂ) * u m + (b : ℂ) * v m) =
      (a : ℂ) * channelInner hu u + (b : ℂ) * channelInner hu v := by
  rw [channelInner_def, channelInner_def, channelInner_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private theorem signalRowVec_convex_comb {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W1 W2 : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) (a b : ℝ) :
    signalRowVec hu ((a : ℂ) • W1 + (b : ℂ) • W2) k =
      fun i ↦ (a : ℂ) * signalRowVec hu W1 k i + (b : ℂ) * signalRowVec hu W2 k i := by
  ext i
  simp [signalRowVec, channelInner_smul_add]

private theorem interfRowVec_convex_comb {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W1 W2 : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) (a b : ℝ) :
    interfRowVec hu ((a : ℂ) • W1 + (b : ℂ) • W2) k =
      fun j ↦ (a : ℂ) * interfRowVec hu W1 k j + (b : ℂ) * interfRowVec hu W2 k j := by
  ext j
  unfold interfRowVec
  split_ifs
  · simp
  · simp [channelInner_smul_add]

private theorem real_smul_matrix_eq {Nb K : ℕ} (a b : ℝ)
    (W1 W2 : Matrix (Fin Nb) (Fin K) ℂ) :
    a • W1 + b • W2 = (a : ℂ) • W1 + (b : ℂ) • W2 := by
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]

/-- Concavity of `beamfocusingSurrogateF1` under explicit convex combinations of $\mathbf{W}$. -/
theorem beamfocusingSurrogateF1_concave_comb {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    {Pb sigmaSq : ℝ} (Wt W1 W2 : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt W1 eps k +
      b * beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt W2 eps k ≤
    beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt ((a : ℂ) • W1 + (b : ℂ) • W2) eps k := by
  rw [beamfocusingSurrogateF1_eq_scaLowerBoundF1 Hb V Pb sigmaSq Wt W1,
    beamfocusingSurrogateF1_eq_scaLowerBoundF1 Hb V Pb sigmaSq Wt W2,
    beamfocusingSurrogateF1_eq_scaLowerBoundF1 Hb V Pb sigmaSq Wt ((a : ℂ) • W1 + (b : ℂ) • W2),
    signalRowVec_convex_comb, interfRowVec_convex_comb]
  exact scaLowerBoundF1_concave_comb _ _
    (effectiveNoiseVar_pos false (fun m ↦ Hb m k) V heps0 heps1 hPb hK hsigma)
    ha hb hab _ _ _ _

/-- Convexity of `beamfocusingSurrogateF2` under explicit convex combinations of $\mathbf{W}$. -/
theorem beamfocusingSurrogateF2_convex_comb {Nb K E : ℕ}
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    {Pb sigmaSq : ℝ} (Wt W1 W2 : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    beamfocusingSurrogateF2 He V Pb sigmaSq Wt ((a : ℂ) • W1 + (b : ℂ) • W2) eps e k ≤
    a * beamfocusingSurrogateF2 He V Pb sigmaSq Wt W1 eps e k +
      b * beamfocusingSurrogateF2 He V Pb sigmaSq Wt W2 eps e k := by
  rw [beamfocusingSurrogateF2_eq_scaUpperBoundF2 He V Pb sigmaSq Wt W1,
    beamfocusingSurrogateF2_eq_scaUpperBoundF2 He V Pb sigmaSq Wt W2,
    beamfocusingSurrogateF2_eq_scaUpperBoundF2 He V Pb sigmaSq Wt ((a : ℂ) • W1 + (b : ℂ) • W2),
    signalRowVec_convex_comb, interfRowVec_convex_comb]
  exact scaUpperBoundF2_convex_comb _ _
    (effectiveNoiseVar_pos true (fun m ↦ He m e) V heps0 heps1 hPb hK hsigma)
    ha hb hab _ _ _ _

/-- Canonical Mathlib `ConcaveOn` statement for `beamfocusingSurrogateF1` in $\mathbf{W}$. -/
theorem concaveOn_beamfocusingSurrogateF1 {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    {Pb sigmaSq : ℝ} (Wt : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    ConcaveOn ℝ Set.univ (fun W ↦ beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt W eps k) := by
  refine ⟨convex_univ, fun W1 _ W2 _ a b ha hb hab ↦ ?_⟩
  rw [real_smul_matrix_eq]
  simpa [smul_eq_mul] using
    beamfocusingSurrogateF1_concave_comb Hb V Wt W1 W2 k heps0 heps1 hPb hK hsigma ha hb hab

/-- Canonical Mathlib `ConvexOn` statement for `beamfocusingSurrogateF2` in $\mathbf{W}$. -/
theorem convexOn_beamfocusingSurrogateF2 {Nb K E : ℕ}
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    {Pb sigmaSq : ℝ} (Wt : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    ConvexOn ℝ Set.univ (fun W ↦ beamfocusingSurrogateF2 He V Pb sigmaSq Wt W eps e k) := by
  refine ⟨convex_univ, fun W1 _ W2 _ a b ha hb hab ↦ ?_⟩
  rw [real_smul_matrix_eq]
  simpa [smul_eq_mul] using
    beamfocusingSurrogateF2_convex_comb He V Wt W1 W2 e k heps0 heps1 hPb hK hsigma ha hb hab

/-! ### Problems P2 and P3: Surrogate Max-Min Problem, Epigraph Reformulation, and SCA Ascent -/

/-- Pairwise SCA surrogate secrecy rate objective
$f_1^{(t)}(\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k,
\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k) -
f_2^{(t)}(\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k,
\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k)$
for legitimate user $k$ against eavesdropper $e$. -/
noncomputable def scaPairSurrogate {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) : ℝ :=
  beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt W eps k -
    beamfocusingSurrogateF2 He V Pb sigmaSq Wt W eps e k

/-- Worst-case SCA surrogate secrecy rate objective
$\min_{k \in \mathcal{K}, e \in \mathcal{E}}
\left(f_1^{(t)}(\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k,
\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k) -
f_2^{(t)}(\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k,
\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k)\right)$
of Problem $\mathcal{P}_2$. -/
noncomputable def minScaSurrogate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin E × Fin K ↦ scaPairSurrogate Hb He V Pb sigmaSq Wt W eps p.1 p.2)

/-- Optimality predicate for Problem $\mathcal{P}_2$: a beamfocusing matrix $\mathbf{W}^\star$
satisfies $\|\mathbf{W}^\star\|_{\mathrm{F}}^2 \le K$ and maximizes `minScaSurrogate` over all
feasible beamfocusing matrices. -/
def IsOptimalP2 {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (Wstar : Matrix (Fin Nb) (Fin K) ℂ) : Prop :=
  IsFeasibleBeamfocusing Wstar ∧
    ∀ W : Matrix (Fin Nb) (Fin K) ℂ,
      IsFeasibleBeamfocusing W →
        minScaSurrogate Hb He V Pb sigmaSq Wt W eps ≤
          minScaSurrogate Hb He V Pb sigmaSq Wt Wstar eps

theorem scaPairSurrogate_def {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) :
    scaPairSurrogate Hb He V Pb sigmaSq Wt W eps e k =
      beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt W eps k -
        beamfocusingSurrogateF2 He V Pb sigmaSq Wt W eps e k := rfl

@[simp, grind =] theorem isOptimalP2_iff {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (Wstar : Matrix (Fin Nb) (Fin K) ℂ) :
    IsOptimalP2 Hb He V Pb sigmaSq Wt eps Wstar ↔
      IsFeasibleBeamfocusing Wstar ∧
        ∀ W : Matrix (Fin Nb) (Fin K) ℂ,
          IsFeasibleBeamfocusing W →
            minScaSurrogate Hb He V Pb sigmaSq Wt W eps ≤
              minScaSurrogate Hb He V Pb sigmaSq Wt Wstar eps := Iff.rfl

theorem minScaSurrogate_le {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) :
    minScaSurrogate Hb He V Pb sigmaSq Wt W eps ≤
      scaPairSurrogate Hb He V Pb sigmaSq Wt W eps e k :=
  Finset.inf'_le (fun p : Fin E × Fin K ↦ scaPairSurrogate Hb He V Pb sigmaSq Wt W eps p.1 p.2)
    (Finset.mem_univ (e, k))

theorem le_minScaSurrogate_iff {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps t : ℝ) :
    t ≤ minScaSurrogate Hb He V Pb sigmaSq Wt W eps ↔
      ∀ (e : Fin E) (k : Fin K), t ≤ scaPairSurrogate Hb He V Pb sigmaSq Wt W eps e k := by
  unfold minScaSurrogate; rw [Finset.le_inf'_iff]
  exact ⟨fun h e k ↦ h (e, k) (Finset.mem_univ (e, k)), fun h p _ ↦ h p.1 p.2⟩

/-- At the expansion iterate $\mathbf{W} = \mathbf{W}^{(t)}$, the pairwise SCA surrogate equals the
exact secrecy rate difference $R_{k,k}(\mathbf{W}^{(t)}, \epsilon) -
R_{e,k}(\mathbf{W}^{(t)}, \epsilon)$. -/
theorem scaPairSurrogate_self {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    scaPairSurrogate Hb He V Pb sigmaSq Wt Wt eps e k =
      secrecyRateDiff Hb He V Pb sigmaSq Wt eps e k := by
  unfold scaPairSurrogate
  rw [secrecyRateDiff_def,
    beamfocusingSurrogateF1_self Hb V Wt k heps0 heps1 hPb hK hsigma,
    beamfocusingSurrogateF2_self He V Wt e k heps0 heps1 hPb hK hsigma]

/-- The pairwise SCA surrogate lower-bounds the signed secrecy rate difference
$R_{k,k}(\mathbf{W}, \epsilon) - R_{e,k}(\mathbf{W}, \epsilon)$. -/
theorem scaPairSurrogate_le_secrecyRateDiff {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    scaPairSurrogate Hb He V Pb sigmaSq Wt W eps e k ≤
      secrecyRateDiff Hb He V Pb sigmaSq W eps e k := by
  unfold scaPairSurrogate
  rw [secrecyRateDiff_def]
  exact sub_le_sub
    (beamfocusingSurrogateF1_le_lueRate Hb V Wt W k heps0 heps1 hPb hK hsigma)
    (eveRate_le_beamfocusingSurrogateF2 He V Wt W e k heps0 heps1 hPb hK hsigma)

/-- The pairwise SCA surrogate lower-bounds the secrecy rate
$S_{e,k}(\mathbf{W}, \epsilon) = [R_{k,k}(\mathbf{W}, \epsilon) -
R_{e,k}(\mathbf{W}, \epsilon)]^+$. -/
theorem scaPairSurrogate_le_secrecyRate {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    scaPairSurrogate Hb He V Pb sigmaSq Wt W eps e k ≤
      secrecyRate Hb He V Pb sigmaSq W eps e k :=
  (scaPairSurrogate_le_secrecyRateDiff Hb He V Wt W e k heps0 heps1 hPb hK hsigma).trans
    (le_secrecyRate Hb He V Pb sigmaSq W eps e k)

/-- The worst-case SCA surrogate objective `minScaSurrogate` of Problem $\mathcal{P}_2$ globally
lower-bounds the true worst-case secrecy rate `minSecrecyRate` of Problem $\mathcal{P}_1$. -/
theorem minScaSurrogate_le_minSecrecyRate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    minScaSurrogate Hb He V Pb sigmaSq Wt W eps ≤
      minSecrecyRate Hb He V Pb sigmaSq W eps := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  rw [le_minSecrecyRate_iff]
  intro e k
  exact (minScaSurrogate_le Hb He V Pb sigmaSq Wt W eps e k).trans
    (scaPairSurrogate_le_secrecyRate Hb He V Wt W e k heps0 heps1 hPb hK hsigma)

/-- When all secrecy rate differences at the expansion iterate $\mathbf{W}^{(t)}$ are non-negative,
`minScaSurrogate` at $\mathbf{W} = \mathbf{W}^{(t)}$ equals `minSecrecyRate` at
$\mathbf{W}^{(t)}$. -/
theorem minScaSurrogate_self_eq_minSecrecyRate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (hdiff : ∀ (e : Fin E) (k : Fin K), 0 ≤ secrecyRateDiff Hb He V Pb sigmaSq Wt eps e k) :
    minScaSurrogate Hb He V Pb sigmaSq Wt Wt eps =
      minSecrecyRate Hb He V Pb sigmaSq Wt eps := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  unfold minScaSurrogate
  rw [minSecrecyRate_def]
  congr 1; ext p
  rw [scaPairSurrogate_self Hb He V Wt p.1 p.2 heps0 heps1 hPb hK hsigma,
    secrecyRate_def, posPart_eq_self (hdiff p.1 p.2)]

/-- Concavity of the pairwise SCA surrogate `scaPairSurrogate` in the beamfocusing matrix
$\mathbf{W}$. -/
theorem scaPairSurrogate_concave_comb {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (Wt W1 W2 : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * scaPairSurrogate Hb He V Pb sigmaSq Wt W1 eps e k +
      b * scaPairSurrogate Hb He V Pb sigmaSq Wt W2 eps e k ≤
    scaPairSurrogate Hb He V Pb sigmaSq Wt ((a : ℂ) • W1 + (b : ℂ) • W2) eps e k := by
  unfold scaPairSurrogate
  have h1 := beamfocusingSurrogateF1_concave_comb Hb V Wt W1 W2 k heps0 heps1 hPb hK hsigma
    ha hb hab
  have h2 := beamfocusingSurrogateF2_convex_comb He V Wt W1 W2 e k heps0 heps1 hPb hK hsigma
    ha hb hab
  linarith

/-- Canonical Mathlib `ConcaveOn` statement for `scaPairSurrogate` in $\mathbf{W}$. -/
theorem concaveOn_scaPairSurrogate {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    ConcaveOn ℝ Set.univ (fun W ↦ scaPairSurrogate Hb He V Pb sigmaSq Wt W eps e k) := by
  refine ⟨convex_univ, fun W1 _ W2 _ a b ha hb hab ↦ ?_⟩
  rw [real_smul_matrix_eq]
  simpa [smul_eq_mul] using
    scaPairSurrogate_concave_comb Hb He V Wt W1 W2 e k heps0 heps1 hPb hK hsigma ha hb hab

/-- Canonical Mathlib `ConcaveOn` statement for the worst-case surrogate objective
`minScaSurrogate` of Problem $\mathcal{P}_2$. -/
theorem concaveOn_minScaSurrogate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    ConcaveOn ℝ Set.univ (fun W ↦ minScaSurrogate Hb He V Pb sigmaSq Wt W eps) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  refine ⟨convex_univ, fun W1 _ W2 _ a b ha hb hab ↦ ?_⟩
  rw [real_smul_matrix_eq, le_minScaSurrogate_iff]
  intro e k
  calc
    a • minScaSurrogate Hb He V Pb sigmaSq Wt W1 eps +
        b • minScaSurrogate Hb He V Pb sigmaSq Wt W2 eps
      ≤ a * scaPairSurrogate Hb He V Pb sigmaSq Wt W1 eps e k +
          b * scaPairSurrogate Hb He V Pb sigmaSq Wt W2 eps e k := by
        simpa [smul_eq_mul] using add_le_add
          (mul_le_mul_of_nonneg_left (minScaSurrogate_le Hb He V Pb sigmaSq Wt W1 eps e k) ha)
          (mul_le_mul_of_nonneg_left (minScaSurrogate_le Hb He V Pb sigmaSq Wt W2 eps e k) hb)
    _ ≤ scaPairSurrogate Hb He V Pb sigmaSq Wt ((a : ℂ) • W1 + (b : ℂ) • W2) eps e k :=
      scaPairSurrogate_concave_comb Hb He V Wt W1 W2 e k heps0 heps1 hPb hK hsigma ha hb hab

private theorem continuous_finset_inf'_surrogate {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have h2 : Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hmin : (fun x ↦ (Finset.cons a s has).inf' (Finset.cons_nonempty has) (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) := by
      ext x
      exact Finset.inf'_cons (f := fun i ↦ f i x) hs
    rw [hmin]
    exact h1.min h2

theorem continuous_beamfocusingSurrogateF1 {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (k : Fin K) :
    Continuous (fun W ↦ beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt W eps k) := by
  unfold beamfocusingSurrogateF1
  have h1 := continuous_channelInner_col (fun m ↦ Hb m k) k
  have h2 := continuous_totalPrecodedPower (K := K) (fun m ↦ Hb m k)
  fun_prop

theorem continuous_beamfocusingSurrogateF2 {Nb K E : ℕ}
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) :
    Continuous (fun W ↦ beamfocusingSurrogateF2 He V Pb sigmaSq Wt W eps e k) := by
  unfold beamfocusingSurrogateF2
  have h1 := continuous_totalPrecodedPower (K := K) (fun m ↦ He m e)
  have h2 := continuous_interfererPower (fun m ↦ He m e) k
  have h3 : ∀ j : Fin K,
      Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦
        channelInner (fun m ↦ He m e) (fun m ↦ W m j)) :=
    fun j ↦ continuous_channelInner_col (fun m ↦ He m e) j
  fun_prop

theorem continuous_minScaSurrogate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) :
    Continuous (fun W ↦ minScaSurrogate Hb He V Pb sigmaSq Wt W eps) := by
  unfold minScaSurrogate
  exact continuous_finset_inf'_surrogate Finset.univ_nonempty fun p _ ↦
    (continuous_beamfocusingSurrogateF1 Hb V Pb sigmaSq Wt eps p.2).sub
      (continuous_beamfocusingSurrogateF2 He V Pb sigmaSq Wt eps p.1 p.2)

/-- Existence of a globally optimal beamfocusing matrix for Problem $\mathcal{P}_2$ via compactness
of the Frobenius power ball $\mathcal{C}_1$ and continuity of `minScaSurrogate`. -/
theorem exists_isOptimalP2 {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) :
    ∃ Wstar : Matrix (Fin Nb) (Fin K) ℂ,
      IsOptimalP2 Hb He V Pb sigmaSq Wt eps Wstar := by
  have hcomp := isCompact_isFeasibleBeamfocusing Nb K
  have hne : {W : Matrix (Fin Nb) (Fin K) ℂ | IsFeasibleBeamfocusing W}.Nonempty :=
    ⟨0, isFeasibleBeamfocusing_zero Nb K⟩
  obtain ⟨Wstar, hWstar, hmax⟩ := hcomp.exists_isMaxOn hne
    (continuous_minScaSurrogate Hb He V Pb sigmaSq Wt eps).continuousOn
  exact ⟨Wstar, hWstar, fun W hW ↦ hmax hW⟩

/-- Feasibility predicate for the epigraph reformulation Problem $\mathcal{P}_3$ with auxiliary
slack variable $\xi$: $\mathcal{C}_1 : \|\mathbf{W}\|_{\mathrm{F}}^2 \le K$ and
$\mathcal{C}_2 : f_1^{(t)}(\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k,
\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k) -
f_2^{(t)}(\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k,
\mathbf{h}_{e\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k) \ge \xi$ for all $k \in \mathcal{K}$ and
$e \in \mathcal{E}$. -/
def IsFeasibleP3 {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps xi : ℝ) : Prop :=
  IsFeasibleBeamfocusing W ∧
    ∀ (e : Fin E) (k : Fin K), xi ≤ scaPairSurrogate Hb He V Pb sigmaSq Wt W eps e k

/-- Optimality predicate for Problem $\mathcal{P}_3$: a pair $(\mathbf{W}^\star, \xi^\star)$ is
feasible for $\mathcal{P}_3$ and maximizes the epigraph variable $\xi$ over all
$\mathcal{P}_3$-feasible pairs $(\mathbf{W}, \xi)$. -/
def IsOptimalP3 {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ)
    (Wstar : Matrix (Fin Nb) (Fin K) ℂ) (xiStar : ℝ) : Prop :=
  IsFeasibleP3 Hb He V Pb sigmaSq Wt Wstar eps xiStar ∧
    ∀ (W : Matrix (Fin Nb) (Fin K) ℂ) (xi : ℝ),
      IsFeasibleP3 Hb He V Pb sigmaSq Wt W eps xi → xi ≤ xiStar

@[simp, grind =] theorem isFeasibleP3_iff {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps xi : ℝ) :
    IsFeasibleP3 Hb He V Pb sigmaSq Wt W eps xi ↔
      IsFeasibleBeamfocusing W ∧
        ∀ (e : Fin E) (k : Fin K), xi ≤ scaPairSurrogate Hb He V Pb sigmaSq Wt W eps e k :=
  Iff.rfl

@[simp, grind =] theorem isOptimalP3_iff {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ)
    (Wstar : Matrix (Fin Nb) (Fin K) ℂ) (xiStar : ℝ) :
    IsOptimalP3 Hb He V Pb sigmaSq Wt eps Wstar xiStar ↔
      IsFeasibleP3 Hb He V Pb sigmaSq Wt Wstar eps xiStar ∧
        ∀ (W : Matrix (Fin Nb) (Fin K) ℂ) (xi : ℝ),
          IsFeasibleP3 Hb He V Pb sigmaSq Wt W eps xi → xi ≤ xiStar := Iff.rfl

/-- Epigraph characterization of $\mathcal{P}_3$ feasibility: $(\mathbf{W}, \xi)$ is feasible for
Problem $\mathcal{P}_3$ if and only if $\mathbf{W}$ satisfies $\|\mathbf{W}\|_{\mathrm{F}}^2 \le K$
and $\xi \le \mathrm{minScaSurrogate}(\dots, \mathbf{W}, \epsilon)$. -/
theorem isFeasibleP3_iff_le_minScaSurrogate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt W : Matrix (Fin Nb) (Fin K) ℂ) (eps xi : ℝ) :
    IsFeasibleP3 Hb He V Pb sigmaSq Wt W eps xi ↔
      IsFeasibleBeamfocusing W ∧ xi ≤ minScaSurrogate Hb He V Pb sigmaSq Wt W eps := by
  rw [isFeasibleP3_iff, le_minScaSurrogate_iff]

/-- For any feasible beamfocusing matrix $\mathbf{W}$, setting $\xi =
\mathrm{minScaSurrogate}(\dots, \mathbf{W}, \epsilon)$ yields a feasible pair $(\mathbf{W}, \xi)$
for Problem $\mathcal{P}_3$. -/
theorem isFeasibleP3_minScaSurrogate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) {W : Matrix (Fin Nb) (Fin K) ℂ} (eps : ℝ)
    (hW : IsFeasibleBeamfocusing W) :
    IsFeasibleP3 Hb He V Pb sigmaSq Wt W eps (minScaSurrogate Hb He V Pb sigmaSq Wt W eps) := by
  rw [isFeasibleP3_iff_le_minScaSurrogate]
  exact ⟨hW, le_rfl⟩

/-- Exact equivalence between the epigraph problem $\mathcal{P}_3$ and the surrogate max-min
problem $\mathcal{P}_2$: $(\mathbf{W}^\star, \xi^\star)$ is optimal for $\mathcal{P}_3$ if and only
if $\mathbf{W}^\star$ is optimal for $\mathcal{P}_2$ and $\xi^\star$ equals the optimal surrogate
value `minScaSurrogate`. -/
theorem isOptimalP3_iff_isOptimalP2 {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ)
    (Wstar : Matrix (Fin Nb) (Fin K) ℂ) (xiStar : ℝ) :
    IsOptimalP3 Hb He V Pb sigmaSq Wt eps Wstar xiStar ↔
      IsOptimalP2 Hb He V Pb sigmaSq Wt eps Wstar ∧
        xiStar = minScaSurrogate Hb He V Pb sigmaSq Wt Wstar eps := by
  constructor
  · rintro ⟨hfeas, hmax⟩
    rw [isFeasibleP3_iff_le_minScaSurrogate] at hfeas
    have hge : minScaSurrogate Hb He V Pb sigmaSq Wt Wstar eps ≤ xiStar :=
      hmax Wstar _ (isFeasibleP3_minScaSurrogate Hb He V Pb sigmaSq Wt eps hfeas.1)
    have hxi : xiStar = minScaSurrogate Hb He V Pb sigmaSq Wt Wstar eps :=
      le_antisymm hfeas.2 hge
    refine ⟨⟨hfeas.1, fun W hW ↦ ?_⟩, hxi⟩
    rw [← hxi]
    exact hmax W _ (isFeasibleP3_minScaSurrogate Hb He V Pb sigmaSq Wt eps hW)
  · rintro ⟨⟨hWstar, hopt⟩, rfl⟩
    refine ⟨isFeasibleP3_minScaSurrogate Hb He V Pb sigmaSq Wt eps hWstar, fun W xi hfeas ↦ ?_⟩
    rw [isFeasibleP3_iff_le_minScaSurrogate] at hfeas
    exact hfeas.2.trans (hopt W hfeas.1)

/-- Existence of a globally optimal solution $(\mathbf{W}^\star, \xi^\star)$ to the convex
epigraph Problem $\mathcal{P}_3$. -/
theorem exists_isOptimalP3 {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) :
    ∃ (Wstar : Matrix (Fin Nb) (Fin K) ℂ) (xiStar : ℝ),
      IsOptimalP3 Hb He V Pb sigmaSq Wt eps Wstar xiStar := by
  obtain ⟨Wstar, hopt⟩ := exists_isOptimalP2 Hb He V Pb sigmaSq Wt eps
  exact ⟨Wstar, minScaSurrogate Hb He V Pb sigmaSq Wt Wstar eps,
    (isOptimalP3_iff_isOptimalP2 Hb He V Pb sigmaSq Wt eps Wstar _).mpr ⟨hopt, rfl⟩⟩

/-- Convexity of the epigraph feasible set `IsFeasibleP3`: any convex combination of two
$\mathcal{P}_3$-feasible pairs $(\mathbf{W}_1, \xi_1)$ and $(\mathbf{W}_2, \xi_2)$ is feasible for
$\mathcal{P}_3$. -/
theorem IsFeasibleP3.convex_comb {Nb K E : ℕ}
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {Wt W1 W2 : Matrix (Fin Nb) (Fin K) ℂ} {eps xi1 xi2 : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : IsFeasibleP3 Hb He V Pb sigmaSq Wt W1 eps xi1)
    (h2 : IsFeasibleP3 Hb He V Pb sigmaSq Wt W2 eps xi2) :
    IsFeasibleP3 Hb He V Pb sigmaSq Wt
      ((a : ℂ) • W1 + (b : ℂ) • W2) eps (a * xi1 + b * xi2) := by
  refine ⟨h1.1.convex_comb ha hb hab h2.1, fun e k ↦ ?_⟩
  calc
    a * xi1 + b * xi2
      ≤ a * scaPairSurrogate Hb He V Pb sigmaSq Wt W1 eps e k +
          b * scaPairSurrogate Hb He V Pb sigmaSq Wt W2 eps e k :=
      add_le_add (mul_le_mul_of_nonneg_left (h1.2 e k) ha)
        (mul_le_mul_of_nonneg_left (h2.2 e k) hb)
    _ ≤ scaPairSurrogate Hb He V Pb sigmaSq Wt ((a : ℂ) • W1 + (b : ℂ) • W2) eps e k :=
      scaPairSurrogate_concave_comb Hb He V Wt W1 W2 e k heps0 heps1 hPb hK hsigma ha hb hab

/-- Canonical Mathlib `Convex ℝ` statement for the epigraph feasible set of Problem
$\mathcal{P}_3$. -/
theorem convex_isFeasibleP3 {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (Wt : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    Convex ℝ {p : Matrix (Fin Nb) (Fin K) ℂ × ℝ |
      IsFeasibleP3 Hb He V Pb sigmaSq Wt p.1 eps p.2} := by
  intro p1 hp1 p2 hp2 a b ha hb hab
  change IsFeasibleP3 Hb He V Pb sigmaSq Wt (a • p1.1 + b • p2.1) eps (a * p1.2 + b * p2.2)
  rw [real_smul_matrix_eq]
  exact hp1.convex_comb heps0 heps1 hPb hK hsigma ha hb hab hp2

/-- Every $\mathcal{P}_3$-feasible pair $(\mathbf{W}, \xi)$ has slack variable $\xi$ upper-bounded
by the true worst-case secrecy rate `minSecrecyRate` at $\mathbf{W}$. -/
theorem IsFeasibleP3.xi_le_minSecrecyRate {Nb K E : ℕ} [NeZero K] [NeZero E]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {Wt W : Matrix (Fin Nb) (Fin K) ℂ} {eps xi : ℝ}
    (hfeas : IsFeasibleP3 Hb He V Pb sigmaSq Wt W eps xi)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    xi ≤ minSecrecyRate Hb He V Pb sigmaSq W eps := by
  rw [isFeasibleP3_iff_le_minScaSurrogate] at hfeas
  exact hfeas.2.trans (minScaSurrogate_le_minSecrecyRate Hb He V Wt W heps0 heps1 hPb hsigma)

/-- When the expansion iterate $\mathbf{W}^{(t)}$ is feasible and has non-negative secrecy rate
differences, the pair $(\mathbf{W}^{(t)}, \mathrm{minSecrecyRate}(\dots, \mathbf{W}^{(t)},
\epsilon))$ is feasible for Problem $\mathcal{P}_3$. -/
theorem isFeasibleP3_self_minSecrecyRate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    {Wt : Matrix (Fin Nb) (Fin K) ℂ} {eps : ℝ}
    (hWt : IsFeasibleBeamfocusing Wt)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (hdiff : ∀ (e : Fin E) (k : Fin K), 0 ≤ secrecyRateDiff Hb He V Pb sigmaSq Wt eps e k) :
    IsFeasibleP3 Hb He V Pb sigmaSq Wt Wt eps
      (minSecrecyRate Hb He V Pb sigmaSq Wt eps) := by
  rw [← minScaSurrogate_self_eq_minSecrecyRate Hb He V Wt heps0 heps1 hPb hsigma hdiff]
  exact isFeasibleP3_minScaSurrogate Hb He V Pb sigmaSq Wt eps hWt

/-- Monotonic objective ascent for an SCA beamfocusing step: if $(\mathbf{W}^{(t+1)},
\xi^{(t+1)})$ is feasible for Problem $\mathcal{P}_3$ and improves upon the current worst-case
secrecy rate $\xi^{(t+1)} \ge \mathrm{minSecrecyRate}(\dots, \mathbf{W}^{(t)}, \epsilon)$, then
$\mathrm{minSecrecyRate}(\dots, \mathbf{W}^{(t)}, \epsilon) \le \xi^{(t+1)} \le
\mathrm{minSecrecyRate}(\dots, \mathbf{W}^{(t+1)}, \epsilon)$. -/
theorem minSecrecyRate_le_of_isFeasibleP3_step {Nb K E : ℕ} [NeZero K] [NeZero E]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {Wt Wnext : Matrix (Fin Nb) (Fin K) ℂ} {eps xiNext : ℝ}
    (hnext : IsFeasibleP3 Hb He V Pb sigmaSq Wt Wnext eps xiNext)
    (himprove : minSecrecyRate Hb He V Pb sigmaSq Wt eps ≤ xiNext)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    xiNext ≤ minSecrecyRate Hb He V Pb sigmaSq Wnext eps ∧
      minSecrecyRate Hb He V Pb sigmaSq Wt eps ≤
        minSecrecyRate Hb He V Pb sigmaSq Wnext eps := by
  have hle : xiNext ≤ minSecrecyRate Hb He V Pb sigmaSq Wnext eps :=
    hnext.xi_le_minSecrecyRate heps0 heps1 hPb hsigma
  exact ⟨hle, himprove.trans hle⟩

/-- Three-way SCA objective ascent chain when all secrecy rate differences at $\mathbf{W}^{(t)}$
are non-negative. -/
theorem IsOptimalP3.minSecrecyRate_mono_of_nonneg {Nb K E : ℕ} [NeZero K] [NeZero E]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {Wt Wnext : Matrix (Fin Nb) (Fin K) ℂ} {eps xiNext : ℝ}
    (hopt : IsOptimalP3 Hb He V Pb sigmaSq Wt eps Wnext xiNext)
    (hWt : IsFeasibleBeamfocusing Wt)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (hdiff : ∀ (e : Fin E) (k : Fin K), 0 ≤ secrecyRateDiff Hb He V Pb sigmaSq Wt eps e k) :
    minSecrecyRate Hb He V Pb sigmaSq Wt eps ≤ xiNext ∧
      xiNext ≤ minSecrecyRate Hb He V Pb sigmaSq Wnext eps ∧
      minSecrecyRate Hb He V Pb sigmaSq Wt eps ≤
        minSecrecyRate Hb He V Pb sigmaSq Wnext eps := by
  have hself := isFeasibleP3_self_minSecrecyRate Hb He V hWt heps0 heps1 hPb hsigma hdiff
  have himprove : minSecrecyRate Hb He V Pb sigmaSq Wt eps ≤ xiNext :=
    hopt.2 Wt _ hself
  have hstep := minSecrecyRate_le_of_isFeasibleP3_step hopt.1 himprove heps0 heps1 hPb hsigma
  exact ⟨himprove, hstep.1, hstep.2⟩

/-- Unconditional monotonic SCA ascent: any optimal solution $(\mathbf{W}^{(t+1)}, \xi^{(t+1)})$ of
Problem $\mathcal{P}_3$ around any feasible iterate $\mathbf{W}^{(t)}$ monotonically improves the
true worst-case secrecy rate `minSecrecyRate` of Problem $\mathcal{P}_1$, without requiring any
sign hypothesis on the secrecy rate differences at $\mathbf{W}^{(t)}$. -/
theorem IsOptimalP3.minSecrecyRate_mono {Nb K E : ℕ} [NeZero K] [NeZero E]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {Wt Wnext : Matrix (Fin Nb) (Fin K) ℂ} {eps xiNext : ℝ}
    (hopt : IsOptimalP3 Hb He V Pb sigmaSq Wt eps Wnext xiNext)
    (hWt : IsFeasibleBeamfocusing Wt)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    minSecrecyRate Hb He V Pb sigmaSq Wt eps ≤
      minSecrecyRate Hb He V Pb sigmaSq Wnext eps := by
  rcases eq_or_lt_of_le (minSecrecyRate_nonneg Hb He V Pb sigmaSq Wt eps) with hzero | hpos
  · rw [← hzero]
    exact minSecrecyRate_nonneg Hb He V Pb sigmaSq Wnext eps
  · have hdiff : ∀ (e : Fin E) (k : Fin K), 0 ≤ secrecyRateDiff Hb He V Pb sigmaSq Wt eps e k := by
      intro e k
      have hsec_pos : 0 < secrecyRate Hb He V Pb sigmaSq Wt eps e k :=
        lt_of_lt_of_le hpos (minSecrecyRate_le Hb He V Pb sigmaSq Wt eps e k)
      rw [secrecyRate_def, posPart_pos_iff] at hsec_pos
      exact hsec_pos.le
    exact (hopt.minSecrecyRate_mono_of_nonneg hWt heps0 heps1 hPb hsigma hdiff).2.2

end Papers.arxiv_2503_14100
