import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/- Prime-power rigidity. Lean 4.25.2 and mathlib v4.25.2. -/
set_option maxHeartbeats 1500000

namespace PrimePowerRigidity

theorem depth_iff {L : ℤ} {p k : ℕ} {D E : ℤ}
    (hf : D * E + 1 = L ^ p) (hk : k ≤ p) :
    L ^ k ∣ D - 1 ↔ L ^ k ∣ E + 1 := by
  have hpow : L ^ p = L ^ k * L ^ (p-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨L ^ (p-k) - a * E, ?_⟩
    linear_combination hf + hpow - E * ha
  · rintro ⟨c, hc⟩
    refine ⟨D * c - L ^ (p-k), ?_⟩
    linear_combination D * hc - hf - hpow

def orbit (y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | m+1 => let z := orbit y m; ((y+1)*z.1+z.2, y*z.1+z.2)

theorem positive_branch_impossible {y q : ℤ} (hy : 2 ≤ y)
    (hey : ¬ y ∣ q) (hq : 1 ≤ q)
    (H r a : ℤ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (s : H = q*r+a) (e : r*r = a*H*y-q) : False := by
  let c := r-a*q*y
  let b := a-q*c
  have ident : c*r = a*a*y-q := by dsimp [c]; rw [s] at e; linear_combination e
  have next : c*c = a*b*y-q := by dsimp [b,c]; rw [s] at e; linear_combination e
  have cn : c ≠ 0 := by
    intro h
    apply hey
    exact ⟨a*a, by rw [h,zero_mul] at ident; linarith⟩
  have aq : 2 ≤ a*y := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ y by omega)]
  have low : r*r ≥ q*(2*r-1)+2 := by
    rw [s] at e
    nlinarith [mul_nonneg (show 0 ≤ a*y-2 by omega) (show 0 ≤ q*r+a by positivity),
      mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ r by omega)]
  have qr : q < r := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*r-1 by omega),
      mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ r-1 by omega)]
  have hc : 1 ≤ c := by
    by_contra! h
    have hn : c ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -c-1 by omega) (show 0 ≤ r by omega),
      mul_nonneg (sq_nonneg a) (show 0 ≤ y by omega)]
  have hb : 1 ≤ b := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a*y by omega) (show b ≤ 0 by omega),
      sq_nonneg c]
  have hdown : a < H := by nlinarith [show 0 < q*r by positivity]
  exact positive_branch_impossible hy hey hq a c b hc hb
    (by dsimp [b]; ring) (by linear_combination next)
termination_by H.toNat
decreasing_by omega

theorem negative_branch_orbit {y q : ℤ} (hy : 2 ≤ y) (hq : 1 ≤ q)
    (H r a : ℤ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (cop : ∃ u v : ℤ, u*a+v*q=1)
    (s : H = q*r+a) (e : r*r = a*H*y+q) :
    q = 1 ∧ ∃ m, orbit y (m+1) = (H,r) := by
  let c := r-a*q*y
  let b := a-q*c
  have ident : c*r = a*a*y+q := by dsimp [c]; rw [s] at e; linear_combination e
  have next : c*c = a*b*y+q := by dsimp [b,c]; rw [s] at e; linear_combination e
  have hc : 1 ≤ c := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show c ≤ 0 by omega) (show 0 ≤ r by omega),
      mul_nonneg (sq_nonneg a) (show 0 ≤ y by omega)]
  have ay : 2 ≤ a*y := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ y by omega)]
  have hca : c ≤ a := by
    by_contra! h
    have z : q ≤ c*q-a := by
      nlinarith [mul_nonneg (show 0 ≤ c-a-1 by omega) (show 0 ≤ q by omega),
        mul_nonneg (show 0 ≤ q-1 by omega) (show 0 ≤ a by omega)]
    have z' := mul_le_mul_of_nonneg_left z (show 0 ≤ a*y by omega)
    have heq : q = a*y*(c*q-a)+c*c := by dsimp [c]; rw [s] at e; linear_combination -e
    nlinarith [mul_nonneg (show 0 ≤ a*y-2 by omega) (show 0 ≤ q by omega), sq_nonneg c]
  obtain ⟨u,v,hu⟩ := cop
  by_cases ht : c = a
  · rw [ht] at ident
    have hqform : q = a*(r-a*y) := by nlinarith
    have had : a ∣ 1 := ⟨u+v*(r-a*y), by linear_combination -hu + v*hqform⟩
    have ha1 : a = 1 := by
      have := Int.le_of_dvd (by decide : (0:ℤ)<1) had
      omega
    have hrc : r = a*q*y+c := by dsimp [c]; ring
    rw [ht,ha1] at hrc
    rw [ha1] at hqform
    have hq1 : q = 1 := by
      by_contra! hn
      nlinarith [mul_pos (show 0 < q-1 by omega) (show 0 < y-1 by omega)]
    refine ⟨hq1, 0, ?_⟩
    simp only [orbit]
    apply Prod.ext <;> simp <;> rw [hq1,ha1] at s <;> rw [hq1] at hrc <;> linarith
  · have hb : 1 ≤ b := by
      by_contra! hn
      by_cases hz : b = 0
      · have aq : a = q*c := by change a-q*c=0 at hz; omega
        have hqd : q ∣ 1 := ⟨u*c+v, by rw [aq] at hu; linear_combination -hu⟩
        have := Int.le_of_dvd (by decide : (0:ℤ)<1) hqd
        have q1 : q = 1 := by omega
        rw [q1] at aq
        omega
      · have hab : a-b = q*c := by dsimp [b]; ring
        have prod : q*c-1 ≤ a*(-b) := by
          nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ -b-1 by omega)]
        have z := mul_le_mul_of_nonneg_left prod (show 0 ≤ y by omega)
        have qc : q ≤ q*c := by nlinarith [mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ c-1 by omega)]
        have hcc : 1 ≤ c*c := by nlinarith [sq_nonneg (c-1)]
        have ltq : c*c < q := by nlinarith [mul_pos (show 0 < a*y by omega) (show 0 < -b by omega)]
        nlinarith [mul_nonneg (show 0 ≤ y-2 by omega) (show 0 ≤ q*c-1 by omega)]
    have cop' : ∃ U V : ℤ, U*b+V*q=1 := ⟨u,v+u*c,by dsimp [b]; linear_combination hu⟩
    have hdown : a < H := by nlinarith [show 0 < q*r by positivity]
    obtain ⟨q1,m,hm⟩ := negative_branch_orbit hy hq a c b hc hb cop'
      (by dsimp [b]; ring) (by linear_combination next)
    refine ⟨q1,m+1,?_⟩
    rw [orbit, hm]
    apply Prod.ext <;> dsimp [c] <;> rw [q1] at s ⊢ <;> nlinarith
termination_by H.toNat
decreasing_by omega

/-- Coefficients of (z + √(z²-1))^k, computed over the integers. -/
private def pell (z : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | k+1 => let b := pell z k; (z*b.1+(z*z-1)*b.2, b.1+z*b.2)

private theorem pell_add (z : ℤ) (i j : ℕ) :
    pell z (i+j) =
      ((pell z i).1*(pell z j).1+(z*z-1)*(pell z i).2*(pell z j).2,
       (pell z i).1*(pell z j).2+(pell z i).2*(pell z j).1) := by
  induction j with
  | zero => simp [pell]
  | succ j ih =>
    rw [Nat.add_succ]
    simp only [pell, ih]
    apply Prod.ext <;> dsimp <;> ring

private theorem orbit_pell (z : ℤ) (m : ℕ) :
    orbit (2*z-2) m =
      ((pell z (m+1)).2,(pell z (m+1)).2-(pell z m).2) := by
  induction m with
  | zero => simp [pell,orbit]
  | succ m ih =>
    simp only [orbit,ih,pell]
    apply Prod.ext <;> dsimp <;> ring

private theorem pell_bounds {z : ℤ} (hz : 2 ≤ z) (k : ℕ) :
    (k:ℤ)+1 ≤ (pell z k).1 ∧ 0 ≤ (pell z k).2 := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    obtain ⟨hv,hu⟩ := ih
    have hv0 : 1 ≤ (pell z k).1 := by omega
    have hz2 : 0 ≤ z*z-1 := by nlinarith [sq_nonneg (z-1)]
    simp only [pell, Nat.cast_succ]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ z-2 by omega) (show 0 ≤ (pell z k).1 by omega),
        mul_nonneg hz2 hu]
    · nlinarith [mul_nonneg (show 0 ≤ z by omega) hu]

private theorem pell_parity (z : ℤ) (k : ℕ) :
    (pell z k).2 % 2 = (k:ℤ) % 2 ∧
      (pell z (k+1)).2 % 2 = ((k:ℤ)+1) % 2 := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    refine ⟨by simpa using ih.2, ?_⟩
    have h : (pell z (k+2)).2 = 2*(z*(pell z (k+1)).2)-(pell z k).2 := by
      simp [pell]; ring
    rw [show k+1+1 = k+2 by omega, h]
    push_cast
    omega

private theorem pell_v_odd {z : ℤ} (hz : Odd z) (k : ℕ) :
    Odd (pell z k).1 := by
  obtain ⟨w,hw⟩ := hz
  induction k with
  | zero => exact ⟨0,by simp [pell]⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨w*(pell z k).1+v+(2*w*w+2*w)*(pell z k).2, ?_⟩
    simp only [pell]
    linear_combination (pell z k).1*hw + hv +
      (z + (2*w+1))*(pell z k).2*hw

private theorem pell_v_mod4 (k : ℕ) :
    (pell 2 k).1 % 4 ≠ 0 ∧ (pell 2 (k+1)).1 % 4 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    have h : (pell 2 (k+2)).1 = 4*(pell 2 (k+1)).1-(pell 2 k).1 := by
      simp [pell]; ring
    rw [show k+1+1 = k+2 by omega,h]
    omega

private theorem divisor_pow_two {v : ℤ} (hv : 0 ≤ v) {n : ℕ}
    (hd : v ∣ (2:ℤ)^n) : ∃ b : ℕ, v = 2^b := by
  lift v to ℕ using hv
  have hn : v ∣ (2:ℕ)^n := by exact_mod_cast hd
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn
  exact ⟨b,by exact_mod_cast hb⟩

theorem orbit_classification {i j m : ℕ} (hi : 0 < i) (hj : 0 < j)
    (heq : (orbit ((2:ℤ)^j) m).1 = 2^i) :
    (2:ℤ)^j = 2 ∧ m = 1 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let z : ℤ := 2^l+1
  have hz : 2 ≤ z := by
    have : (0:ℤ) < 2^l := by positivity
    dsimp [z]; omega
  have hy : (2:ℤ)^(l+1) = 2*z-2 := by dsimp [z]; rw [pow_succ]; ring
  rw [hy,orbit_pell] at heq
  change (pell z (m+1)).2 = 2^i at heq
  obtain ⟨i',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hpar := (pell_parity z (m+1)).1
  rw [heq,pow_succ] at hpar
  push_cast at hpar
  let k := (m+1)/2
  have hmk : m+1 = k+k := by dsimp [k]; omega
  have hu := congrArg Prod.snd (pell_add z k k)
  change (pell z (k+k)).2 = _ at hu
  have hdiv : (pell z k).1 ∣ (2:ℤ)^(i'+1) := by
    refine ⟨2*(pell z k).2,?_⟩
    rw [← heq,hmk,hu]; dsimp; ring
  have hb := (pell_bounds hz k).1
  have hkp : 0 < k := by omega
  obtain ⟨b,hbpow⟩ := divisor_pow_two (by omega) hdiv
  have bpos : b ≠ 0 := by intro e; rw [e,pow_zero] at hbpow; omega
  obtain ⟨b',rfl⟩ := Nat.exists_eq_succ_of_ne_zero bpos
  have hl : l = 0 := by
    by_contra! hn
    obtain ⟨l',hl'⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hzodd : Odd z := ⟨2^l',by dsimp [z]; rw [hl',pow_succ]; ring⟩
    obtain ⟨v,hv⟩ := pell_v_odd hzodd k
    rw [pow_succ] at hbpow
    omega
  have hz2 : z = 2 := by simp [z,hl]
  rw [hz2] at hbpow hb
  have hb0 : b' = 0 := by
    by_contra! hn
    obtain ⟨b'',he⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [he,pow_succ,pow_succ] at hbpow
    have := (pell_v_mod4 k).1
    omega
  rw [hb0] at hbpow
  norm_num at hbpow
  exact ⟨by simp [hl],by omega⟩


set_option maxHeartbeats 2000000

def U (y : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k+2 => (y+2)*U y (k+1)-U y k

theorem orbit_U (y : ℤ) (m : ℕ) :
    orbit y m = (U y (m+1), U y (m+1)-U y m) := by
  induction m with
  | zero => simp [orbit,U]
  | succ m ih =>
    simp only [orbit,ih,U]
    apply Prod.ext <;> dsimp <;> ring

theorem U_add (y : ℤ) (d m : ℕ) :
    U y (m+(d+1)) = U y (d+1)*U y (m+1)-U y d*U y m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [U]
  | one => rw [Nat.add_comm 1, U.eq_3]; simp [U]; ring
  | more m i j =>
    rw [show m+2+(d+1)=m+(d+1)+2 by omega,U,
      show m+(d+1)+1=m+1+(d+1) by omega,j,i]
    simp only [U]
    ring

theorem U_dvd (y : ℤ) {d k : ℕ} (hd : 0 < d) (h : d ∣ k) : U y d ∣ U y k := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨b,rfl⟩ := h
  induction b with
  | zero => simp [U]
  | succ b ih =>
    rw [Nat.mul_succ,U_add]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

theorem U_bound {y : ℤ} (hy : 2 ≤ y) (k : ℕ) :
    (k:ℤ) ≤ U y k ∧ U y k + 1 + k ≤ U y (k+1) := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    rw [U.eq_3]
    push_cast
    constructor
    · omega
    · nlinarith [mul_nonneg (show 0 ≤ y-2 by omega) (show 0 ≤ U y (k+1) by omega)]

theorem U_mod (y : ℤ) (k : ℕ) : y ∣ U y k - k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more k i j =>
    obtain ⟨u,hu⟩ := i
    obtain ⟨v,hv⟩ := j
    refine ⟨U y (k+1)+2*v-u,?_⟩
    rw [U]; push_cast at *
    linear_combination 2*hv-hu

theorem U_expansion (y : ℤ) (k : ℕ) :
    y*y ∣ 6*U y k - 6*k - ((k:ℤ)^3-k)*y := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more k i j =>
    obtain ⟨u,hu⟩ := i
    obtain ⟨v,hv⟩ := j
    obtain ⟨w,hw⟩ := U_mod y (k+1)
    refine ⟨6*w+2*v-u,?_⟩
    rw [U]; push_cast at *
    linear_combination 2*hv-hu+6*y*hw

theorem cast_two {l : ℕ} (hp : Nat.Prime l) : (2:ℤ) ≤ l := by exact_mod_cast hp.two_le

theorem pow_two_le {l j : ℕ} (hp : Nat.Prime l) (hj : 0 < j) : (2:ℤ) ≤ (l:ℤ)^j := by
  have hl := cast_two hp
  exact le_trans hl (by simpa using (pow_le_pow_iff_right₀ (show (1:ℤ)<l by omega)).mpr hj)

theorem U_not_square {l j : ℕ} (hp : Nat.Prime l) (hl : l ≠ 2) (hj : 0 < j) :
    ¬ (l:ℤ)*l ∣ U ((l:ℤ)^j) l := by
  rintro ⟨z,hz⟩
  by_cases ht : l = 3
  · subst l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    cases j with
    | zero => norm_num [U] at hz; omega
    | succ j =>
      norm_num [U,pow_succ] at hz
      ring_nf at hz
      omega
  obtain ⟨v,hv⟩ := U_expansion ((l:ℤ)^j) l
  obtain ⟨u,hu⟩ := dvd_pow_self (l:ℤ) (by omega : j ≠ 0)
  rw [hz,hu] at hv
  have hd : (l:ℤ) ∣ 6 := by
    refine ⟨6*z-((l:ℤ)^2-1)*u-u*u*v,?_⟩
    apply mul_left_cancel₀ (show (l:ℤ) ≠ 0 from by have := cast_two hp; omega)
    linear_combination -hv
  have h6 : l ∣ 2*3 := by exact_mod_cast (show (l:ℤ) ∣ 2*3 by simpa using hd)
  rcases hp.dvd_mul.mp h6 with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := hp.two_le
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h
    have := hp.two_le
    omega

theorem odd_impossible {l i j m : ℕ} (hp : Nat.Prime l) (hl : l ≠ 2)
    (hi : 0 < i) (hj : 0 < j) (heq : (orbit ((l:ℤ)^j) m).1 = (l:ℤ)^i) : False := by
  let y := (l:ℤ)^j
  rw [orbit_U] at heq
  change U y (m+1) = (l:ℤ)^i at heq
  have hd : (l:ℤ) ∣ (↑(m+1:ℕ) : ℤ) := by
    have h := dvd_trans (dvd_pow_self (l:ℤ) (by omega : j ≠ 0)) (U_mod y (m+1))
    rw [heq] at h
    simpa using dvd_sub (dvd_pow_self (l:ℤ) (by omega : i ≠ 0)) h
  have hdn : l ∣ m+1 := by exact_mod_cast hd
  have hdiv := U_dvd y hp.pos hdn
  rw [heq] at hdiv
  have hy : 2 ≤ y := pow_two_le hp hj
  have big : (l:ℤ) < U y l := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hk, Nat.succ_eq_add_one]
    have := U_bound hy k
    omega
  have hl2 := cast_two hp
  obtain ⟨w,hw⟩ : ∃ w : ℕ, U y l = w := ⟨(U y l).toNat,by omega⟩
  rw [hw] at hdiv
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hp).mp (show w ∣ l^i by exact_mod_cast hdiv)
  have hb' : U y l = (l:ℤ)^b := by rw [hw,hb];simp
  rw [hb'] at big
  have b2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp at big
    omega
  apply U_not_square hp hl hj
  change (l:ℤ)*l ∣ U y l
  rw [hb',← sq]
  exact pow_dvd_pow _ b2

set_option maxHeartbeats 2400000

theorem square_unit {l : ℕ} (hp : Nat.Prime l) {v : ℤ} (hv : 1 ≤ v)
    (hn : ¬ (l:ℤ) ∣ v) : ¬ (l:ℤ) ∣ v*v := by
  lift v to ℕ using (by omega : 0 ≤ v)
  intro h
  have hd : l ∣ v*v := by exact_mod_cast h
  have h' : l ∣ v := (hp.dvd_mul.mp hd).elim id id
  exact hn (by exact_mod_cast h')

theorem cop_unit {l : ℕ} (hp : Nat.Prime l) {q : ℤ} (hq : 1 ≤ q)
    (hn : ¬ (l:ℤ) ∣ q) : IsCoprime q (l:ℤ) := by
  lift q to ℕ using (by omega : 0 ≤ q)
  have hg := Nat.gcd_eq_gcd_ab q l
  have hcp : Nat.Coprime l q := hp.coprime_iff_not_dvd.mpr (fun h => hn (by exact_mod_cast h))
  rw [hcp.symm.gcd_eq_one] at hg
  exact ⟨Nat.gcdA q l, Nat.gcdB q l,by push_cast at hg;linear_combination -hg⟩

theorem normalized {l i f : ℕ} (hp : Nat.Prime l) (hi : 0 < i) (hl : 0 < f)
    {x H y A C j : ℤ} (hH : H=(l:ℤ)^i) (hy : y=(l:ℤ)^f) (hx : x=H*y)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (oA : ¬ (l:ℤ) ∣ A) (oC : ¬ (l:ℤ) ∣ C)
    (hdif : C-A=x*j) (hs : A*C+j=x*H) :
    l=2 ∧ x=8 ∧ H=4 ∧ A=11 ∧ C=3 := by
  have H2 : 2 ≤ H := hH.symm ▸ pow_two_le hp hi
  have y2 : 2 ≤ y := hy.symm ▸ pow_two_le hp hl
  have Hpos : 0 < H := by omega
  have dH : (l:ℤ) ∣ H := by rw [hH]; exact dvd_pow_self _ (by omega)
  have dy : (l:ℤ) ∣ y := by rw [hy]; exact dvd_pow_self _ (by omega)
  have dx : (l:ℤ) ∣ x := by rw [hx]; exact dvd_mul_of_dvd_left dH _
  have x2 : 2*H ≤ x := by nlinarith only [hx,mul_nonneg Hpos.le (sub_nonneg.mpr y2)]
  have xp : 2 ≤ x := by omega
  rcases lt_trichotomy j 0 with hn | hz | hpj
  · let q := -j
    let a := H-q*C
    have qp : 1 ≤ q := by dsimp [q]; omega
    have eqN : C*C = a*x+q := by
      dsimp [a,q]; linear_combination hs + C*hdif
    have eqH : H=q*C+a := by dsimp [a]; ring
    have oq : ¬ (l:ℤ) ∣ q := by
      intro h
      apply square_unit hp hC oC
      rw [eqN]
      exact dvd_add (dvd_mul_of_dvd_right dx _) h
    have copH : IsCoprime q H := by rw [hH]; exact (cop_unit hp qp oq).pow_right
    have qsmall : q < x := by
      by_contra! h
      have z : x-1 ≤ x*C-1 := by nlinarith only [mul_nonneg (show 0 ≤ x by omega) (sub_nonneg.mpr hC)]
      have eq : x*H=C*C+q*(x*C-1) := by dsimp [q]; linear_combination -hs - C*hdif
      nlinarith only [eq, mul_le_mul h z (show 0 ≤ x-1 by omega) (show 0 ≤ q by omega),
        mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x-H-1 by omega),
        show 0 < C*C by positivity]
    have ap : 1 ≤ a := by
      by_contra! h
      by_cases az : a=0
      · rw [az,add_zero] at eqH
        apply square_unit hp hC oC
        rw [eqN,az,zero_mul,zero_add]
        obtain ⟨u,v,hu⟩ := cop_unit hp hC oC
        obtain ⟨w,hw⟩ := dH
        exact ⟨u*w+v*q,by linear_combination -q*hu - u*eqH + u*hw⟩
      · nlinarith only [eqN, qsmall,sq_nonneg C,
          mul_nonneg (show 0 ≤ -a-1 by omega) (show 0 ≤ x by omega)]
    obtain ⟨F,g,hfg⟩ := copH
    have cop : ∃ U V : ℤ, U*a+V*q=1 :=
      ⟨g,F+g*C,by linear_combination hfg - g*eqH⟩
    have en : C*C=a*H*y+q := by rw [eqN,hx]; ring
    obtain ⟨q1,m,hm⟩ := negative_branch_orbit y2 qp H C a hC ap cop eqH en
    have heq : (orbit ((l:ℤ)^f) (m+1)).1 = (l:ℤ)^i := by rw [← hy,hm]; exact hH
    have ll : l=2 := by by_contra h; exact odd_impossible hp h hi hl heq
    subst l
    push_cast at heq hy
    obtain ⟨hy2,hm1⟩ := orbit_classification hi hl heq
    have yy : y=2 := hy.trans hy2
    rw [yy,hm1] at hm
    norm_num [orbit] at hm
    have HH : H=4 := by omega
    have CC : C=3 := by omega
    have xx : x=8 := by rw [hx,HH,yy]; norm_num
    have jj : j = -1 := by change -j=1 at q1; omega
    rw [xx,CC,jj] at hdif
    exact ⟨rfl,xx,HH,by omega,CC⟩
  · rw [hz, mul_zero] at hdif
    have ca : C=A := by omega
    apply False.elim
    apply square_unit hp hA oA
    rw [hz,ca,add_zero] at hs
    rw [hs]
    exact dvd_mul_of_dvd_left dx _
  · let a := H-j*A
    have e : A*A=a*x-j := by dsimp [a]; linear_combination hs - A*hdif
    have ap : 1 ≤ a := by
      by_contra! h
      nlinarith only [e,sq_nonneg A,hpj,mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) (show 0 ≤ x by omega)]
    have ep : A*A=a*H*y-j := by rw [e,hx]; ring
    have nd : ¬ y ∣ j := by
      intro h
      apply square_unit hp hA oA
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right dx _) (dvd_trans dy h)
    exact False.elim (positive_branch_impossible y2 nd (by omega : 1 ≤ j)
      H A a hA ap (by dsimp [a]; ring) ep)

set_option maxHeartbeats 2200000

theorem exact_classification {l p t : ℕ} (hp : Nat.Prime l)
    {D E : ℤ} (hD : 1 < D) (hE : 1 < E) (hf : D*E+1=(l:ℤ)^p)
    (hd : (l:ℤ)^t ∣ D-1) (he : (l:ℤ)^t ∣ E+1)
    (nd : ¬ (l:ℤ)^(t+1) ∣ D-1) (ne : ¬ (l:ℤ)^(t+1) ∣ E+1)
    (hdeep : p < 4*t) :
    (p=2*t ∧ D=(l:ℤ)^t+1 ∧ E=(l:ℤ)^t-1) ∨
    (p=3*t ∧ D=((l:ℤ)^t)^2+(l:ℤ)^t+1 ∧ E=(l:ℤ)^t-1) ∨
    (l=2 ∧ p=11 ∧ t=3 ∧ D=89 ∧ E=23) := by
  have ll := cast_two hp
  have ll' : (1:ℤ) < l := by omega
  let x : ℤ := (l:ℤ)^t
  have hx : 2 ≤ x := pow_two_le hp (by omega : 0 < t)
  obtain ⟨A, hA⟩ := hd
  obtain ⟨C, hC⟩ := he
  change D - 1 = x * A at hA
  change E + 1 = x * C at hC
  have ha : 1 ≤ A := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega) (show A ≤ 0 by omega)]
  have hc : 1 ≤ C := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega) (show C ≤ 0 by omega)]
  have dlo : x + 1 ≤ D := by nlinarith [mul_nonneg (show 0 ≤ x by omega) (sub_nonneg.mpr ha)]
  have elo : x - 1 ≤ E := by nlinarith [mul_nonneg (show 0 ≤ x by omega) (sub_nonneg.mpr hc)]
  have h2 : (l : ℤ) ^ (2*t) = x*x := by
    simp [x, two_mul, pow_add]
  have h3 : (l : ℤ) ^ (3*t) = x*x*x := by
    rw [show 3*t = t+t+t by omega, pow_add, pow_add]
  have size2 : (l : ℤ) ^ (2*t) ≤ (l:ℤ) ^ p := by
    rw [h2, ← hf]
    nlinarith [mul_le_mul dlo elo (show 0 ≤ x-1 by omega) (show 0 ≤ D by omega)]
  have hexp : 2*t ≤ p := by
    by_contra! h
    exact (not_lt_of_ge size2) (pow_lt_pow_right₀ (by omega : (1 : ℤ) < l) h)
  let B : ℤ := (l:ℤ) ^ (p-2*t)
  have split : (l : ℤ)^p = x*x*B := by
    rw [← h2]; dsimp [B]; rw [← pow_add, Nat.add_sub_of_le hexp]
  have prod : (x*A+1)*(x*C-1)+1 = x*x*B := by
    rw [show x*A+1 = D by omega, show x*C-1 = E by omega, hf, split]
  let j := B-A*C
  have hj : C-A = x*j := by
    apply mul_left_cancel₀ (show x ≠ 0 by omega)
    change x*(C-A) = x*(x*(B-A*C))
    linear_combination prod
  have oa : ¬ (l:ℤ) ∣ A := by
    rintro ⟨k,hk⟩
    apply nd
    exact ⟨k,by rw [hA,hk,pow_succ];dsimp [x];ring⟩
  have oc : ¬ (l:ℤ) ∣ C := by
    rintro ⟨k,hk⟩
    apply ne
    exact ⟨k,by rw [hC,hk,pow_succ];dsimp [x];ring⟩
  have sum : A*C+j=B := by dsimp [j];ring
  have Bp : 0 < B := by dsimp [B];positivity
  by_cases eq : p = 2*t
  · left
    have heq : D*E=(x+1)*(x-1) := by rw [eq,h2] at hf; nlinarith
    have dd : D=x+1 := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left elo (show 0 ≤ D by omega),
        mul_pos (show 0 < D-(x+1) by omega) (show 0 < x-1 by omega)]
    rw [dd] at heq
    exact ⟨eq,dd,mul_left_cancel₀ (show x+1 ≠ 0 by omega) heq⟩
  right
  have jn : j ≠ 0 := by
    intro h
    rw [h,mul_zero] at hj
    rw [h,add_zero,show C=A by omega] at sum
    apply square_unit hp ha oa
    rw [sum]
    exact dvd_pow_self _ (by omega)
  by_cases low : p ≤ 3*t
  · left
    have bx : B ≤ x := (pow_le_pow_iff_right₀ ll').mpr (by omega : p-2*t ≤ t)
    have hh : x+1 ≤ A ∧ 1 ≤ C := by
      rcases lt_or_gt_of_ne jn with neg | pos
      · have hgap : x ≤ A-C := by
          nlinarith [mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ -j-1 by omega)]
        omega
      · have hgap : x ≤ C-A := by
          nlinarith [mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ j-1 by omega)]
        nlinarith [mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ C by omega)]
    have db : x*(x+1)+1 ≤ D := by
      nlinarith [mul_nonneg (show 0 ≤ x by omega) (sub_nonneg.mpr hh.1)]
    have sz : x*x*x ≤ D*E+1 := by
      nlinarith [mul_le_mul db elo (show 0 ≤ x-1 by omega) (show 0 ≤ D by omega)]
    rw [← h3,hf] at sz
    have pe : p=3*t := by have := (pow_le_pow_iff_right₀ ll').mp sz;omega
    rw [pe,h3] at hf
    have dd : D=x*(x+1)+1 := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left elo (show 0 ≤ D by omega),
        mul_pos (show 0 < D-(x*(x+1)+1) by omega) (show 0 < x-1 by omega)]
    have ee : E=x-1 := by
      apply mul_left_cancel₀ (show D ≠ 0 by omega)
      rw [dd] at hf ⊢
      nlinarith
    exact ⟨pe,by change D=x^2+x+1;rw [dd];ring,ee⟩
  right
  let H : ℤ := (l:ℤ)^(p-3*t)
  let y : ℤ := (l:ℤ)^(4*t-p)
  have xy : x=H*y := by dsimp [x,H,y]; rw [← pow_add];congr 1;omega
  have bx : B=x*H := by dsimp [B,x,H];rw [← pow_add];congr 1;omega
  rw [bx] at sum
  obtain ⟨hl,xx,HH,aa,cc⟩ := normalized hp (by omega : 0 < p-3*t)
    (by omega : 0 < 4*t-p) (show H=_ from rfl) (show y=_ from rfl) xy ha hc oa oc hj sum
  subst l
  have inj := (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective
  have tt : t=3 := inj (show (2:ℤ)^t=2^3 from xx)
  have pp : p-3*t=2 := inj (show (2:ℤ)^(p-3*t)=2^2 from HH)
  rw [xx,aa] at hA
  rw [xx,cc] at hC
  exact ⟨rfl,by omega,tt,by omega,by omega⟩

set_option maxHeartbeats 2000000

/-- For every prime base, the two valuations coincide. If their common
value exceeds n/4, the ordered pair is in the following list. -/
theorem prime_power_rigidity {l n D E : ℕ} (hp : Nat.Prime l)
    (_hn : 0 < n) (hD : 1 < D) (hE : 1 < E) (hf : l^n-1 = D*E) :
    (D-1).factorization l = (E+1).factorization l ∧
    (∀ t : ℕ, t = (D-1).factorization l → n < 4*t →
      (n=2*t ∧ 2 < l^t ∧ D=l^t+1 ∧ E=l^t-1) ∨
      (n=3*t ∧ 2 < l^t ∧ D=(l^t)^2+l^t+1 ∧ E=l^t-1) ∨
      (l=2 ∧ n=11 ∧ t=3 ∧ D=89 ∧ E=23)) := by
  have hl := hp.two_le
  have pp : 0 < l^n := pow_pos hp.pos _
  have fn : D*E+1=l^n := by omega
  have fi : (D:ℤ)*E+1=(l:ℤ)^n := by exact_mod_cast fn
  have dlt : D-1 < l^n := by nlinarith [Nat.sub_le D 1]
  have elt : E+1 < l^n := by nlinarith
  have db : ∀ k : ℕ, (l:ℤ)^k ∣ (D:ℤ)-1 ↔ k ≤ (D-1).factorization l := by
    intro k
    rw [← hp.pow_dvd_iff_le_factorization (by omega : D-1 ≠ 0),
      show (D:ℤ)-1 = ((D-1:ℕ):ℤ) by rw [Int.natCast_sub (by omega : 1 ≤ D)];simp]
    norm_cast
  have eb : ∀ k : ℕ, (l:ℤ)^k ∣ (E:ℤ)+1 ↔ k ≤ (E+1).factorization l := by
    intro k
    rw [← hp.pow_dvd_iff_le_factorization (by omega : E+1 ≠ 0)]
    norm_cast
  have lim : ∀ a : ℕ, 0 < a → a < l^n → a.factorization l ≤ n := by
    intro a ha h
    exact (pow_le_pow_iff_right₀ (show 1 < l by omega)).mp
      (le_trans (Nat.le_of_dvd ha (Nat.ordProj_dvd a l)) h.le)
  have eq : (D-1).factorization l = (E+1).factorization l := by
    apply le_antisymm
    · exact (eb _).mp ((depth_iff fi (lim _ (by omega) dlt)).mp ((db _).mpr le_rfl))
    · exact (db _).mp ((depth_iff fi (lim _ (by omega) elt)).mpr ((eb _).mpr le_rfl))
  refine ⟨eq,?_⟩
  intro t ht deep
  have h := exact_classification hp (by exact_mod_cast hD : (1:ℤ) < D)
    (by exact_mod_cast hE : (1:ℤ) < E) fi
    ((db t).mpr ht.le) ((eb t).mpr (by omega))
    (fun h => by have := (db _).mp h; omega) (fun h => by have := (eb _).mp h; omega) deep
  rcases h with ⟨p,d,e⟩ | ⟨p,d,e⟩ | ⟨a,b,c,d,e⟩
  · have es : E+1=l^t := by exact_mod_cast (show (E:ℤ)+1=(l:ℤ)^t by omega)
    exact Or.inl ⟨p,by omega,by exact_mod_cast d,by omega⟩
  · have es : E+1=l^t := by exact_mod_cast (show (E:ℤ)+1=(l:ℤ)^t by omega)
    exact Or.inr (Or.inl ⟨p,by omega,by exact_mod_cast d,by omega⟩)
  · exact Or.inr (Or.inr ⟨a,b,c,by omega,by omega⟩)

#print axioms prime_power_rigidity

set_option maxHeartbeats 1200000

/-- Each listed row realizes its asserted depth. -/
theorem converse {l n t D E : ℕ} (hp : Nat.Prime l)
    (casesList : (n=2*t ∧ 2 < l^t ∧ D=l^t+1 ∧ E=l^t-1) ∨
      (n=3*t ∧ 2 < l^t ∧ D=(l^t)^2+l^t+1 ∧ E=l^t-1) ∨
      (l=2 ∧ n=11 ∧ t=3 ∧ D=89 ∧ E=23)) :
    0 < n ∧ 1 < D ∧ 1 < E ∧ l^n-1=D*E ∧ n < 4*t ∧
    (D-1).factorization l=t ∧ (E+1).factorization l=t := by
  suffices h : 0 < n ∧ 1 < D ∧ 1 < E ∧ l^n-1=D*E ∧ n < 4*t ∧
      (E+1).factorization l=t by
    obtain ⟨a,b,c,d,e,f⟩ := h
    exact ⟨a,b,c,d,e,(prime_power_rigidity hp a b c d).1.trans f,f⟩
  rcases casesList with ⟨rfl,h,rfl,rfl⟩ | ⟨rfl,h,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have ht : t ≠ 0 := by intro e;rw [e,pow_zero] at h;omega
    refine ⟨by omega,by omega,by omega,?_,by omega,?_⟩
    · rw [Nat.mul_comm 2,pow_mul]
      have e : (l^t+1)*(l^t-1)+1=(l^t)^2 := by
        have a : l^t-1+1=l^t := by omega
        nlinarith [congrArg (fun x : ℕ => (l^t+1)*x) a]
      omega
    · rw [show l^t-1+1=l^t by omega,Nat.factorization_pow_self hp]
  · have ht : t ≠ 0 := by intro e;rw [e,pow_zero] at h;omega
    refine ⟨by omega,by omega,by omega,?_,by omega,?_⟩
    · rw [Nat.mul_comm 3,pow_mul]
      have e : ((l^t)^2+l^t+1)*(l^t-1)+1=(l^t)^3 := by
        have a : l^t-1+1=l^t := by omega
        nlinarith [congrArg (fun x : ℕ => ((l^t)^2+l^t+1)*x) a]
      omega
    · rw [show l^t-1+1=l^t by omega,Nat.factorization_pow_self hp]
  · refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
    have h := (hp.pow_dvd_iff_le_factorization (k:=3) (by decide : 23+1 ≠ 0)).mp (by decide)
    have g : ¬ 4 ≤ (23+1 : ℕ).factorization 2 :=
      fun h => (by decide : ¬ 2^4 ∣ 23+1) ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
    omega

#print axioms converse
end PrimePowerRigidity
