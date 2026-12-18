# Two-frequency weights and correlation tests for Mersenne numbers

Research note dated 17 December 2026 (Yuto Niwa; AI-assisted research and AI-generated manuscript).

- `main.tex`: self-contained paper proofs of a two-frequency weight with summable composite error and a three-sample obstruction for composite Mersenne numbers; counterexamples and a summary of unresolved approaches.
- `check.py` and `verification.txt`: reproducible finite tests (`python3 check.py`, Python standard library only). These are not proofs of universal claims.

**Status:** Neither infinitude nor finitude of Mersenne primes has been proved. The paper proofs have not been independently peer reviewed or formally verified. The key distribution/recurrence estimates over prime exponents remain open. No priority or novelty claim is made. The original rigidity theorem in the repository is separate from this note. See the manuscript for the scope of previously reported Lean results and the limits of their verification.

## 研究成果の要約

奇素数 $p$ に対して $M_p=2^p-1$ とします。今回の二つの結果は、個々の指数で素数と合成数を区別するための評価です。メルセンヌ素数の無限性・有限性はいずれも未証明です。

### 1. 合成数が重みの和に与える誤差を抑える

[原稿第2節](main.tex)では、最大公約数から作った符号列の二つの周波数 $1,2p+1$ を使い、非負の重み $V_p$ を定義しました。$M_p$ が素数のときだけ $I_p=1$、ほかは $I_p=0$ とします。紙上で導いた評価は

$$
0\le V_p-I_p\le \frac{(\pi/2)^4}{(2p+1)^2}
$$

です。このため、整数 $X\ge5$ に対して $p\ge X$ の素数指数をいくつ集めても、合成数に由来する重みの合計は $\pi^4/(64(X-1))$ 以下です。

**残る条件** は、任意に大きい $X$ で、この上限を超える重みの和を持つ有限の素数指数集合を見つけられると、素数値の存在を前提にせずに示すことです。この重みに関して合成数側の評価を得ました。別の重みを使った旧来のLean定理の仮定を一括して解消したとは言えません。

### 2. 三つの相関和のうち少なくとも一つに合成性が現れる

[原稿第3節](main.tex)では、$p\ge5$ とし、$n=\lfloor(p-1)/4\rfloor$ とします。長さ $n$ の二つの連続する添字区間とその和集合について、各添字を $p$ に関して反転した位置も含めて相関和を計算します。$M_p$ が素数なら三つともゼロです。合成数なら、三つのうち少なくとも一つの絶対値は $8n/5$ 以上になります。

例えば $p=11$ では $M_p=2047=23\cdot89$ で、相関和は $(-8,8,0)$ です。一つの和がゼロでも、残る二つが合成性を示します。この判定を使うには、三つが同時に小さくなる指数が無限にあることを別に示す必要があります。相関の定義には $M_p$ の素因数情報を使います。

### 3. 表現数の総和から特定の位置の奇偶を推測する方法の限界

[原稿第4節](main.tex)では、$u^2+4a^2+3b^2=2^n$ を満たす互いに素な正の奇数の組 $(a,b)$ の数を $H_n(u)$ とします。$u=1$ と $3$ の値を交換しても、両方を含む奇数の先頭からの累積和は変わりません。これは集計で失われる情報に関する指摘です。交換後の列が実際の整数解から生じるとは仮定しません。

実際の整数例でも、$n=59$ では $u=7$ が原稿の素因数条件を通過しても $H_{59}(1)=0$ です。$n=37$ では $u=1$ 自身が条件を通過しても $H_{37}(1)=2$ で偶数です。いずれも、条件を通過すれば必要な奇数性が得られるという推論への反例です。

### 検証範囲

- 二つの一般的な評価はAIが作成した紙上証明です。査読・Leanによる形式検証・新規性の確認は未了です。
- [Pythonコード](check.py)で二周波数重みを7指数で浮動小数点検算し、三つの相関和を11指数で整数検算しました。[出力](verification.txt)には上記の整数例も含みます。再実行はこのディレクトリで `python3 check.py` を実行します。
- 類数を用いる重みと小素因数の篩については、[原稿第5節](main.tex)に未検証の草稿として概要を記載しました。先行する剛性定理のLean検証は今回の一般証明には及びません。
