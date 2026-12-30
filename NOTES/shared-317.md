# SF09 · Independent Mellin arguments and finite perturbative orders

[Issue #317](https://github.com/jxi24/DISFact/issues/317) · `DISFact/Renorm/ConvolutionSlots.lean` · namespace `DISFact.ConvolutionSlots`

## Specialization to DIS

`orders k` filters a finite product by 2j + r + s = k. Membership is equivalent to the equation by `mem_orders`. The equivalent nested bounds in `bounded_orders` allow j through ⌊k/2⌋ and r through k − 2j, fixing s by subtraction. This guards against truncated natural subtraction before using it as an index. A finite set counts each triple once. `orders_through_four` enumerates the first five powers with respectively 1, 2, 4, 6 and 9 triples. At k = 2, the (0,1,1) term would be lost by imposing even PDF powers.

`dis_orders` restricts to the s = 0 face, recovering the DIS index pair (j, k − 2j). This restricts the sum algebraically. It does not eliminate a physical second hadron. To embed the DIS pairing, take the test h(u,v) = f(u) and the spectator coefficient deltaOne. Then `pair_delta_right` gives exactly `conv A f x`. The left delta check tests the opposite orientation. Both hold for coupled tests too, retaining the appropriate fixed spectator argument. The active slot uses the unmodified R.8 prescription, including its subtraction from 0 to x.

## Domain and exchange

`pair A B h x y` evaluates the B slot first and the A slot second. `Admissible` requires an interior fraction, coefficient regularity and interval integrability for the subtracted plus term, the lower tail and the regular term. `IteratedDomain` checks the inner slices including the outer subtraction point and checks the resulting outer convolution. This supplies a sufficient domain for this particular order.

For h(u,v) = f(u)g(v), `domain_product` transfers the two one-slot obligations by scaling. `pair_product` and `pair_product_swap` use homogeneity of totalized interval integrals. They do not by themselves establish integrability. Apply `domain_product` in both orders when giving those identities their distributional interpretation.

For a coupled measurement, establish both ordered domains and joint absolute integrability after the plus subtractions. For example put H(z,w) = h(x/z,y/w)/(zw). The product of the two plus kernels on the upper rectangle multiplies H(z,w) − H(1,w) − H(z,1) + H(1,1). Bound that mixed difference against both endpoint singularities. Also control the regular and mixed terms, lower tails, and edge restrictions from delta contributions. Apply Fubini to the resulting integrable pieces. Passing a regulator limit through them needs an additional limit theorem. This remains an obligation of the specific measurement. No Drell–Yan kinematics or new PDF definition is assumed.
