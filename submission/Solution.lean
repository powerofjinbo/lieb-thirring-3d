import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# PC-579. Formal supplement to the bound of Jinbo Zhang

The results here are components of a partial bound on the spectral ratio.
The Fourier analysis, trace estimates and finite certificate files used in
the paper also require the written argument and the independent verifier.
This file makes no claim to prove the conjectured sharp bound.
-/

namespace FourierProjections

section Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unequal-leg angular inequality after applying the projection.
For complex vectors use the underlying real inner product. -/
theorem asymmetric (x y : E) (a : ℝ) (ha : 0 ≤ a) :
    inner ℝ x y ≤ a * ‖y‖ ^ 2 + ‖x + y‖ ^ 2 / (4 * (1 + a)) := by
  have h := sq_nonneg ‖x - (1 + 2 * a) • y‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at h
  rw [norm_add_sq_real, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [h]

/-- A test vector for the three-letter remainder. The estimate also
applies to a Hilbert-Schmidt isometry in place of a single vector. -/
theorem remainderNorm (u v : E) (h : ‖u‖ = ‖v‖) :
    |inner ℝ v (u - v)| / 2 = ‖u - v‖ ^ 2 / 4 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u v]
  have t := sq_nonneg ‖u - v‖
  rw [norm_sub_sq_real, h] at t
  rw [abs_of_nonpos (by linarith only [t]), norm_sub_sq_real, h]
  ring

theorem telescopeCharge (u v : E) (h : ‖u‖ = ‖v‖) (i j a b : ℝ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hu : ‖u - v‖ ≤ 2 * (i * a + j * b)) :
    |inner ℝ v (u - v)| / 2 ≤ (i + j) * (i * a^2 + j * b^2) := by
  rw [remainderNorm u v h]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have h2 := mul_nonneg (mul_nonneg hi hj) (sq_nonneg (a - b))
  linarith only [h1, h2]

end Angular

section Tilt

/-- Algebraic sufficient condition for the tilted derivative terms.
Here w² is the density gradient term and z² is the potential term. -/
theorem tiltBound (r b d p k w z : ℝ) (hr : r < 1)
    (hk : d^2 + p^2/4 + r/(1-r) * (b + d - p/2)^2 ≤ k) :
    -(1-r)*w^2 + (r*b+d-p/2)*2*z*w + (r*b^2+d*p-k)*z^2 ≤ 0 := by
  have h : 0 < 1-r := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hk (sq_nonneg z)
  have h₂ := mul_le_mul_of_nonneg_left h₁ h.le
  field_simp at h₂
  apply le_of_mul_le_mul_left _ h
  linarith only [h₂, sq_nonneg ((1-r)*w - (r*b+d-p/2)*z)]

theorem tiltEndpoint (b d p k w z : ℝ) (hv : b + d = p/2)
    (hk : d^2 + p^2/4 ≤ k) :
    -(1-(1:ℝ))*w^2 + (b+d-p/2)*2*z*w + (b^2+d*p-k)*z^2 ≤ 0 := by
  have he : b = p/2 - d := by linarith
  rw [hv, he]
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg z)]

/-- Majorization of the square root for the polynomial integral.
Multiplication by X² and the substitution X = t² give the bound used
by the verifier, including at X = 0. -/
theorem sqrtMajorant (t c : ℝ) (ht : 0 ≤ t) (hc : 0 < c) :
    t ≤ (5*c + 15*t^2/c - 5*t^4/c^3 + t^6/c^5)/16 := by
  field_simp
  have hn : 0 ≤ (t-c)^4 * (t^2 + 4*t*c + 5*c^2) := by positivity
  linarith only [hn]

end Tilt

#print axioms asymmetric
#print axioms telescopeCharge
#print axioms tiltBound
#print axioms tiltEndpoint
#print axioms sqrtMajorant

end FourierProjections

namespace FourierProjections.ThreeSite

inductive Site | A | B | C
  deriving DecidableEq

open Site

abbrev Word := List Site

def keep (l : Word) := l.filter (· == C)
def drop (l : Word) := l.filter (· != C)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Apply a word in three isometries to the fixed vector v. -/
noncomputable def act (R : Site → E →ₗᵢ[ℝ] E) (v : E) : Word → E
  | [] => v
  | x :: l => R x (act R v l)

variable (R : Site → E →ₗᵢ[ℝ] E) (v : E)

lemma preserved (l : Word) : ‖act R v l‖ = ‖v‖ := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [act, LinearIsometry.norm_map, ih]

lemma parity (hc : R C v = -v) (l : Word) :
    act R v (keep l) = v ∨ act R v (keep l) = -v := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    cases x with
    | A => simpa [keep] using ih
    | B => simpa [keep] using ih
    | C =>
      have h : keep (C :: l) = C :: keep l := by simp [keep]
      rw [h,act]
      rcases ih with h | h
      · exact Or.inr (by rw [h,hc])
      · exact Or.inl (by rw [h, map_neg, hc, neg_neg])

private lemma oneStep (hc : R C v = -v) (x : Site) (l : Word) :
    ‖R x (act R v l) - act R v (keep l)‖ ≤
      ‖act R v l - act R v (keep l)‖ + ‖R x v - v‖ := by
  let a := act R v (keep l)
  calc
    _ = ‖R x (act R v l - a) + (R x a - a)‖ := by
      rw [map_sub]; congr 1; dsimp [a]; abel
    _ ≤ ‖R x (act R v l - a)‖ + ‖R x a - a‖ := norm_add_le _ _
    _ = _ := by
      rw [LinearIsometry.norm_map]
      congr 1
      change ‖R x (act R v (keep l)) - act R v (keep l)‖ = ‖R x v - v‖
      rcases parity R v hc l with h | h
      · rw [h]
      · rw [h, map_neg, neg_sub_neg, norm_sub_rev]

lemma vectorError (hc : R C v = -v) (l : Word) :
    ‖act R v l - act R v (keep l)‖ ≤
      (l.count A : ℝ) * ‖R A v - v‖ + (l.count B : ℝ) * ‖R B v - v‖ := by
  induction l with
  | nil => simp [act,keep]
  | cons x l ih =>
    cases x with
    | A =>
      have ht : keep (A :: l) = keep l := by simp [keep]
      rw [ht,act]
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : A ≠ B),
                 Nat.cast_add, Nat.cast_one]
      linarith only [ih, oneStep R v hc A l]
    | B =>
      have ht : keep (B :: l) = keep l := by simp [keep]
      rw [ht,act]
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : B ≠ A),
                 Nat.cast_add, Nat.cast_one]
      linarith only [ih, oneStep R v hc B l]
    | C =>
      have ht : keep (C :: l) = C :: keep l := by simp [keep]
      rw [ht,act,act, ← map_sub, LinearIsometry.norm_map,
          List.count_cons_of_ne (by decide : C ≠ A), List.count_cons_of_ne (by decide : C ≠ B)]
      exact ih

/-- Cost after one occurrence of C has been deleted. -/
noncomputable def charge (l : Word) : ℝ :=
  ((l.count A : ℝ) + l.count B) *
    ((l.count A : ℝ) * (‖R A v - v‖ / 2)^2 + (l.count B : ℝ) * (‖R B v - v‖ / 2)^2)

lemma oneLetter (hc : R C v = -v) (l : Word) :
    |inner ℝ v (act R v l - act R v (keep l))|/2 ≤ charge R v l := by
  let u := act R v l
  let w := act R v (keep l)
  have hnorm : ‖u‖ = ‖w‖ := by dsimp [u,w]; rw [preserved,preserved]
  have hdist : ‖u - w‖ ≤ 2 * ((l.count A : ℝ)*(‖R A v - v‖/2) +
                               (l.count B : ℝ)*(‖R B v - v‖/2)) := by
    dsimp [u,w]
    linarith only [vectorError R v hc l]
  have hh := telescopeCharge u w hnorm (l.count A) (l.count B)
    (‖R A v - v‖/2) (‖R B v - v‖/2) (by positivity) (by positivity) hdist
  have he : |inner ℝ w (u - w)| = |inner ℝ v (u - w)| := by
    have hw : w = v ∨ w = -v := parity R v hc l
    rcases hw with e | e
    · rw [e]
    · rw [e, inner_neg_left, abs_neg]
  rw [he] at hh
  exact hh

/-- Interaction between C and the pair AB, in the normalization of the note. -/
noncomputable def interaction (tr : Word → ℝ) (l : Word) : ℝ :=
  (tr l - tr (drop l) - tr (keep l) + tr []) / 4

/-- The complete three-letter telescope. For the application, take v to
be the isometry at C as a Hilbert-Schmidt vector, R to act by left
multiplication, and tr to be real trace with the identity subtracted.
In that case head is the identity R_C - 1 = -2 P_C under the trace. -/
theorem wordRemainder (hc : R C v = -v) (tr : Word → ℝ)
    (cyc : ∀ a b : Word, tr (a ++ b) = tr (b ++ a))
    (head : ∀ a : Word, tr (C :: a) - tr a = -2 * inner ℝ v (act R v a))
    (l : Word) : |interaction tr l| ≤ (l.count C : ℝ) * charge R v l := by
  by_cases hmem : C ∈ l
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hmem
    have hstep (s t : Word) : tr (s ++ C :: t) - tr (s ++ t) =
        -2 * inner ℝ v (act R v (t ++ s)) := by
      rw [cyc s (C :: t), cyc s t, List.cons_append, head]
    have hcalc : interaction tr (a ++ C :: b) = interaction tr (a ++ b) -
        inner ℝ v (act R v (b ++ a) - act R v (keep (b ++ a))) / 2 := by
      have h₁ := hstep a b
      have h₂ := hstep (keep a) (keep b)
      simp only [interaction,keep,drop,List.filter_append,List.filter_cons,
        beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, if_false, if_true,
        inner_sub_right]
      unfold keep at h₂
      linarith only [h₁,h₂]
    have hc₁ : charge R v (a ++ C :: b) = charge R v (a ++ b) := by
      simp only [charge,List.count_append,List.count_cons_of_ne (by decide : C ≠ A),
                 List.count_cons_of_ne (by decide : C ≠ B)]
    have hc₂ : charge R v (b ++ a) = charge R v (a ++ b) := by
      simp only [charge,List.count_append,add_comm (b.count A) (a.count A),
                 add_comm (b.count B) (a.count B)]
    have hcnt : ((a ++ C :: b).count C : ℝ) = ((a ++ b).count C : ℝ) + 1 := by
      simp [List.count_append,add_assoc]
    rw [hcalc, hc₁, hcnt, sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₃ := oneLetter R v hc (b ++ a)
    rw [hc₂] at h₃
    have hi := wordRemainder hc tr cyc head (a ++ b)
    linarith only [h₃,hi]
  · have h₁ : drop l = l := List.filter_eq_self.mpr (by
      intro a ha; have h : a ≠ C := by rintro rfl; contradiction
      simp [h])
    have h₂ : keep l = [] := List.filter_eq_nil_iff.mpr (by
      intro a ha; have h : a ≠ C := by rintro rfl; contradiction
      simp [h])
    simp [interaction,h₁,h₂,List.count_eq_zero.mpr hmem]
termination_by l.length
decreasing_by subst_vars; simp

#print axioms wordRemainder
end FourierProjections.ThreeSite


namespace FourierProjections.ThreeSite

/- Real Hilbert-Schmidt geometry on complex matrices. The second index
comes first in the flattened vector so trace is a sum by columns. -/
open Matrix Site
variable {ι : Type*}

abbrev HS (ι : Type*) := EuclideanSpace ℂ (ι × ι)

noncomputable def pack (X : Matrix ι ι ℂ) : HS ι :=
  WithLp.toLp 2 (fun ij ↦ X ij.2 ij.1)

noncomputable def unpack (u : HS ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ u (j,i)

lemma unpack_pack (X : Matrix ι ι ℂ) : unpack (pack X) = X := rfl
lemma pack_unpack (u : HS ι) : pack (unpack u) = u := rfl

variable [Fintype ι]

lemma hsInner (X Y : Matrix ι ι ℂ) :
    inner ℝ (pack X) (pack Y) = (trace (Xᴴ * Y)).re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Complex.re_sum, pack, PiLp.toLp_apply, trace, diag_apply, mul_apply,
             conjTranspose_apply]
  have h (x y : ℂ) : inner ℝ x y = (star x * y).re := by
    rw [mul_comm]
    rfl
  simp only [h]

noncomputable def leftMultiply (X : Matrix ι ι ℂ) : HS ι →ₗ[ℝ] HS ι where
  toFun v := pack (X * unpack v)
  map_add' v w := by
    have h : unpack (v+w) = unpack v + unpack w := rfl
    rw [h, Matrix.mul_add]
    rfl
  map_smul' r v := by
    have h : unpack (r • v) = r • unpack v := rfl
    rw [h, Matrix.mul_smul]
    rfl

variable [DecidableEq ι]

noncomputable def mir (X : Matrix ι ι ℂ) := 1 - (X + X)

lemma mirUnitary (X : Matrix ι ι ℂ) (h : Xᴴ = X) (h' : X*X = X) :
    (mir X)ᴴ * mir X = 1 := by
  simp only [mir, conjTranspose_sub, conjTranspose_one, conjTranspose_add, h, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, h', Matrix.one_mul, Matrix.mul_one]
  abel

noncomputable def mirIso (X : Matrix ι ι ℂ) (h : Xᴴ = X) (h' : X*X = X) :
    HS ι →ₗᵢ[ℝ] HS ι :=
  (leftMultiply (mir X)).isometryOfInner (by
    intro u v
    change inner ℝ (pack (mir X * unpack u)) (pack (mir X * unpack v)) = _
    rw [hsInner, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (mir X)ᴴ, mirUnitary X h h', Matrix.one_mul, ← hsInner,
        pack_unpack, pack_unpack])

variable (P : Site → Matrix ι ι ℂ)
variable (h : ∀ i, (P i)ᴴ = P i) (e : ∀ i, P i * P i = P i)

noncomputable def evaluate : Word → Matrix ι ι ℂ
  | [] => 1
  | a :: l => mir (P a) * evaluate l

lemma evalAppend (a b : Word) :
    evaluate P (a++b) = evaluate P a * evaluate P b := by
  induction a with
  | nil => simp [evaluate]
  | cons x l ih => rw [List.cons_append,evaluate,ih,evaluate,Matrix.mul_assoc]

noncomputable def moment (l : Word) : ℝ := (trace (evaluate P l)).re

lemma cycTrace (a b : Word) : moment P (a++b) = moment P (b++a) := by
  rw [moment, moment, evalAppend, evalAppend, trace_mul_comm]

noncomputable def actions := fun i ↦ mirIso (P i) (h i) (e i)

lemma applyMat (i : Site) (Y : Matrix ι ι ℂ) :
    actions P h e i (pack Y) = pack (mir (P i) * Y) := rfl

lemma actEval (l : Word) :
    act (actions P h e) (pack (P C)) l = pack (evaluate P l * P C) := by
  induction l with
  | nil => rw [act,evaluate,Matrix.one_mul]
  | cons x l ih => rw [act,ih,applyMat,evaluate,Matrix.mul_assoc]

lemma fixedNeg : actions P h e C (pack (P C)) = -pack (P C) := by
  rw [applyMat,mir,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,e C]
  rw [show P C - (P C + P C) = -P C by abel]
  rfl

lemma headTrace (a : Word) :
    moment P (C::a) - moment P a =
    -2 * inner ℝ (pack (P C)) (act (actions P h e) (pack (P C)) a) := by
  rw [actEval,hsInner,h C,← Matrix.mul_assoc,
     trace_mul_comm (P C * evaluate P a),← Matrix.mul_assoc,e C]
  simp only [moment, evaluate, mir, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
             trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  ring

lemma overlap (i : Site) :
    (‖actions P h e i (pack (P C)) - pack (P C)‖ / 2)^2 =
    (trace (P i * P C)).re := by
  have d : actions P h e i (pack (P C)) - pack (P C) =
        -((2 : ℝ) • pack (P i * P C)) := by
    rw [applyMat,mir,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul]
    change pack (P C) - (pack (P i * P C) + pack (P i * P C)) - pack (P C) = _
    rw [two_smul]
    abel
  rw [d, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), ← real_inner_self_eq_norm_sq,
      hsInner, Matrix.conjTranspose_mul, h C, h i, Matrix.mul_assoc,
      ← Matrix.mul_assoc (P i), e i, trace_mul_comm (P C), Matrix.mul_assoc, e C]

include h e in
/-- The three-site trace remainder for arbitrary orthogonal projections
on a finite-dimensional complex space, without a common rank assumption. -/
theorem matrixRemainder (l : Word) :
    |interaction (moment P) l| ≤ (l.count C : ℝ) *
      (((l.count A : ℝ) + l.count B) * ((l.count A : ℝ) * (trace (P A * P C)).re +
       (l.count B : ℝ) * (trace (P B * P C)).re)) := by
  have ht := wordRemainder (actions P h e) (pack (P C)) (fixedNeg P h e)
    (moment P) (cycTrace P) (headTrace P h e) l
  rw [charge, overlap P h e A, overlap P h e B] at ht
  exact ht

#print axioms matrixRemainder
end FourierProjections.ThreeSite
/-!
A rational proof of the final comparison. All input constants have
already been rounded in the adverse direction. Their enclosures are
verified by proof/combine.py. The cube roots a and b may be replaced
by any nonnegative quantities satisfying the two cubic upper bounds.
-/

namespace FourierProjections

set_option maxHeartbeats 800000 in
private theorem boundA (u a : ℝ) (hu : 0 ≤ u) (hp : u ≤ 0.177069436)
    (ha : a^3 ≤ (1 + 0.271493086420*u) * (1 + 0.181227190611*u) *
                   (1 + 0.018383150294*u)) :
    a ≤ 1.027637982873 - 0.09 * (0.177069436 - u) := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by linarith)
  have h₂ := pow_le_pow_left₀ hu hp 2
  have h₃ := pow_le_pow_left₀ hu hp 3
  linarith only [hp, ha, h₂, h₃]

private theorem boundB (u b : ℝ) (hp : u ≤ 0.177069436)
    (hb : b^3 ≤ 1 - u/9) :
    b ≤ 0.993398387354 + 0.05 * (0.177069436 - u) := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by linarith)
  linarith only [hp, hb, sq_nonneg (0.177069436 - u), pow_nonneg (sub_nonneg.mpr hp) 3]

/- Eliminate the gap and the gradient fraction. Here q is T/(K_cl I).
The conclusion is the cube form of the claimed kinetic estimate. -/
set_option maxHeartbeats 1200000 in
theorem familyRatio (q u a b g : ℝ) (hq : 0 ≤ q) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (ha : a^3 ≤ (1 + 0.271493086420*u) * (1 + 0.181227190611*u) *
                   (1 + 0.018383150294*u))
    (hb : b^3 ≤ 1 - u/9)
    (he : 1 ≤ (1.000007960325 * 1.13510772)^2 * (1-u/9) * q^3)
    (hpos : 0.949794180794 + 0.179029631230*g ≤ q*a)
    (hneg : 0.929919786411 - 2.274691157337*g ≤ q*b) :
    1 ≤ 1.123895^2 * q^3 := by
  rcases le_total u 0.177069436 with hp | hp
  · have hA := mul_le_mul_of_nonneg_left (boundA u a hu hp ha) hq
    have hB := mul_le_mul_of_nonneg_left (boundB u b hp hb) hq
    have hgap : 0.94834409506 ≤
        (1 - 0.07296251148)*(q*a) + 0.07296251148*(q*b) := by
      linarith only [hpos, hneg, hg]
    have hmul := mul_le_mul_of_nonneg_left hp hq
    have hj : 0.94834409506 ≤ q * 1.025139775992 := by
      linarith only [hA,hB,hgap,hmul,hq]
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.94834409506) hj 3
    linarith only [hc, pow_nonneg hq 3]
  · have hmul := mul_le_mul_of_nonneg_right hp (pow_nonneg hq 3)
    linarith only [he,hmul,pow_nonneg hq 3]

#print axioms familyRatio

end FourierProjections
