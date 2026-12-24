# spaceflight-math-lean

宇宙航行に使われる数学を、[Lean 4](https://lean-lang.org) で機械検証した定理集です。
Machine-checked mathematics for spaceflight, in Lean 4 with Mathlib.

A machine-readable index of all theorems is in [`theorems.json`](theorems.json).

## 日本語

### 何を証明したか

**テーマ1: 姿勢制御**

人工衛星の代表的な姿勢制御（クォータニオン・フィードバック）について、次の2つを証明しました。

1. **必ず止まる** (`attitude_control_converges`): どんな姿勢から、どんな速さで回転していても、衛星は必ず目標姿勢に向き、回転が止まります。
2. **そのような運動は必ず存在する** (`exists_controlled_motion`): どの初期状態からも、制御された運動が未来のすべての時刻で定まります。1の定理が「対象のない空の主張」ではないことの保証です。

トルクは `u = -k ε - D ω` です。`ε` は姿勢誤差クォータニオンのベクトル部、`ω` は角速度、`k > 0`、`D` は正定値行列です。式に慣性行列 `J` が入らないので、**衛星の質量分布を正確に知らなくても結論が成り立ちます**。

**テーマ2: 磁気による回転の停止（Bドット系の制御）**

放出直後などに回転している衛星を、電磁石と地球の磁場だけで止める制御です。磁気モーメントは `m = k (ω × B)` です。

地球の磁場を、軸に沿った双極子（棒磁石）とみなします。

1. **赤道上以外なら必ず止まる** (`detumbling_converges_inclined_orbit`): 軌道が赤道面から少しでも傾いた円軌道なら、どんな回転も必ず止まります。
2. **赤道上は本当に例外** (`detumbling_fails_equatorial_orbit`): 赤道上の円軌道では、いつまでも止まらない運動の例があります。
3. **そのような運動は必ず存在する** (`exists_detumbling_motion_dipole`)。
4. **一般の磁場での十分条件** (`detumbling_converges`): 双極子でなくても、磁場の向きが十分に動き続けるなら止まります。極軌道はこの条件を満たします (`detumbling_converges_polar_orbit`)。

### 人が確かめる箇所

証明の正しさは Lean が判定します。人が読む必要があるのは、定義と定理の文だけです。テーマ2では [`SpaceflightMath/DetumblingStatement.lean`](SpaceflightMath/DetumblingStatement.lean) と [`SpaceflightMath/InclinedOrbitStatement.lean`](SpaceflightMath/InclinedOrbitStatement.lean)、上に挙げた定理の文です。テーマ1では次の2か所です。

- [`SpaceflightMath/Statement.lean`](SpaceflightMath/Statement.lean): 運動方程式と用語の定義（約50行、証明なし）
- [`SpaceflightMath/AttitudeControl.lean`](SpaceflightMath/AttitudeControl.lean) の `attitude_control_converges` と、[`SpaceflightMath/Existence.lean`](SpaceflightMath/Existence.lean) の `exists_controlled_motion` の、`:=` より前の部分

符号や係数の書き間違いは [`SpaceflightMath/Conventions.lean`](SpaceflightMath/Conventions.lean) の定理で検査しています。

### この定理が言っていないこと

理想化した剛体モデルについての定理です。トルクの上限、センサーの誤差や遅れ、離散時間の制御、外乱、柔軟構造、ホイールの角運動量、収束の速さ、動く目標の追尾は扱っていません。目標姿勢へ遠回りする場合があること（unwinding）も排除していません。実機の安全性を保証するものではありません。

テーマ2の `m = k (ω × B)` は、Bドット則 `m = -k dB/dt` から、軌道運動による磁場の変化の項を省いたものです。省かない場合は小さな回転が残りうるため、この定理の対象外です。楕円軌道、地球の自転による磁軸の動き、双極子以外の磁場成分も扱っていません。止まるまでの時間は保証しておらず、赤道に近い軌道では非常に長くなることがあります。

## English

### What is proved

**Topic 1: attitude control.** For a rigid spacecraft with inertia matrix `J`, body angular velocity `ω` and attitude error quaternion `(η, ε)`, under the feedback torque `u = -k ε - D ω`:

1. `attitude_control_converges`: if `J` is symmetric positive definite, `k > 0` and `D` is positive definite, then **every** motion satisfies `ω(t) → 0` and `R(η(t), ε(t)) → I`, from any initial attitude and any initial angular velocity. The control law does not use `J`.
2. `exists_controlled_motion`: from every initial angular velocity and every initial unit quaternion, a motion exists for all `t ≥ 0`.

```lean
theorem attitude_control_converges
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hD : PositiveDefinite D)
    (h : IsControlledMotion J D k ω η ε) :
    Tendsto ω atTop (𝓝 0) ∧
      Tendsto (fun t => rotationMatrix (η t) (ε t)) atTop (𝓝 1)
```

**Topic 2: magnetic detumbling.** With the magnetic dipole `m = k (ω × B)` and `k > 0`:

1. `detumbling_converges_inclined_orbit`: in a dipole field, on every circular orbit that is not equatorial, `ω(t) → 0` for **every** motion.
2. `detumbling_fails_equatorial_orbit`: on the equatorial orbit there is a motion that never slows down, so the exception is real.
3. `exists_detumbling_motion_dipole`: a motion exists for all `t ≥ 0` from every initial state.
4. `detumbling_converges`: a sufficient condition for general fields. If the field sweeps (within every time window of some fixed length it crosses every plane through the origin; it is also bounded, bounded away from zero, and has a bounded derivative), then `ω(t) → 0`. Polar orbits satisfy it (`detumbling_converges_polar_orbit`).

```lean
theorem detumbling_converges_inclined_orbit
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hμ : μ ≠ 0) (hn : 0 < n)
    (hi : Real.sin i ≠ 0) (h : IsDetumblingMotion J k (dipoleField μ n i) ω R) :
    Tendsto ω atTop (𝓝 0)
```

### What a human has to check

Only the definitions in `SpaceflightMath/Statement.lean`, `SpaceflightMath/DetumblingStatement.lean` and `SpaceflightMath/InclinedOrbitStatement.lean`, and the statements of the main theorems. Sign conventions are cross-checked by the theorems in `SpaceflightMath/Conventions.lean`, in particular `R' = R [ω]ₓ`.

### What is not covered

Actuator saturation, sensor noise or delay, sampled control, disturbance torques, flexible modes, wheel momentum, convergence rates and moving targets. Unwinding (reaching the target by the long way round) is not excluded. This is a theorem about an idealised model, not a safety certificate for flight hardware.

For detumbling, `m = k (ω × B)` is the B-dot law `m = -k dB/dt` without the term from the change of the field along the orbit. The full B-dot law can leave a small residual rotation and is not covered. Elliptic orbits, the rotation of the tilted geomagnetic dipole with the Earth, and higher field harmonics are not covered either. No rate of convergence is claimed; near the equator it can be very slow.

### Method

The energy `k (|ε|² + (1-η)²) + ½ ω·Jω` decreases at rate `ω·Dω`. Two applications of a Barbalat-type lemma (`barbalat`) give `ω → 0` and then `ε → 0`. Existence uses Picard–Lindelöf on a cut-off vector field; the cutoff only changes the speed along trajectories, so the energy bound shows that it is never active.

For detumbling in a sweeping field, the energy decreases at rate `k |ω × B|²`, so `ω × B → 0` and the torque vanishes. The angular momentum is then almost constant in inertial space over each window. When the field is orthogonal to it, `ω` is almost parallel to `B` and the energy `½ ω·Jω` must be small.

For inclined orbits, the field is periodic, so a compactness argument gives a limit motion with constant energy (LaSalle's principle). It is a torque-free rotation with `ω` parallel to the field at all times. If its energy were nonzero, Euler's equations would turn this into a polynomial identity in `exp (2int)`, whose lowest coefficients are contradictory.

### Background

The mathematics is classical; the contribution here is the machine-checked proof.

- B. Wie and P. M. Barba, *Quaternion Feedback for Spacecraft Large Angle Maneuvers*, Journal of Guidance, Control, and Dynamics, 1985.
- J. T.-Y. Wen and K. Kreutz-Delgado, *The Attitude Control Problem*, IEEE Transactions on Automatic Control, 1991.
- G. Avanzini and F. Giulietti, *Magnetic Detumbling of a Rigid Spacecraft*, Journal of Guidance, Control, and Dynamics 35, 1326–1334, 2012. [doi:10.2514/1.53074](https://doi.org/10.2514/1.53074)

The proofs of the detumbling theorems were worked out for this repository. They have not been compared in detail with the published proof.

## Build

```sh
lake exe cache get
lake build
lake env lean Audit.lean   # fails if anything beyond the three standard axioms is used
```

Lean and Mathlib versions: v4.37.1.

## Provenance

Statements and proofs were written by Claude (Anthropic) at the request of [@hirokisnd](https://github.com/hirokisnd) and checked by Lean. They have not been reviewed by a control engineer.

License: Apache-2.0.
