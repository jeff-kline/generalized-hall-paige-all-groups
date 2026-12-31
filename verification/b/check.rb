require "digest"
require "json"
def check(t)
 raise "failed at #{caller.first}" unless t
end
def v2(n)
 (n & -n).bit_length - 1
end
s=File.binread("../data/CompleteDatabase")
check Digest::SHA256.hexdigest(s)=="8ce74de1bbd8daf68ddd563ac97d0cc2c0f80ec3ba68a5d85947b76b80154c57"
s=s.gsub(/\\\r?\n/,"").split("rec(").select{|r|r[/\bname := "([^"]+)"/,1]=="B"}
check s.size==1
a=JSON.parse(s.first.split("mats := ")[1].split(" )")[0])
h=306129918735099415756800
n=4154781481226426191177580544000000
r=[1,3968055,23113728,2370830336,11174042880]
check r==a.map{|m|m[0].sum} && n==h*r.sum && r.all?{|x|h%x==0}
check r.map{|x|v2(h/x)}==[38,38,26,18,30]
check [a[3][1][1],a[4][2][2],a[2][4][4],a[4][4][4]]==[2097152,16707600,18942336,9198053712]
check a[1][1][1]>0 && a[2][2][2]==0 && a[3][3][3]>0
check 2*(a[4][4][4]/2-r[2]/2)>r[4]/2-r[2]/2
check 354883595661213696000 == h/r[1]*4600 && r[1]*2816==r[4] && r[4]%r[2]!=0 && 2*2816>4600
puts "Local counts and collapsed adjacency checks passed"
def check_offsets(rows,set,n)
 check rows.all?{|t| t.sum%n==0}
 3.times{|j|check rows.map{|r|r[j]%n}.sort==set.map{|x|x%n}.sort}
end
def centered(k)
 (-k..k).map{|x|y=(x+2*k)%(2*k+1)-k;[x,y,-x-y]}
end
rows=[[4,4,-8],[5,5,-10],[6,6,-12],[7,7,-14],[8,8,-16],[9,12,20],[10,13,18],[11,11,19],[12,14,15],[13,15,13],[14,18,9],[15,9,17],[16,19,6],[17,20,4],[18,16,7],[19,17,5],[20,10,11]]
check_offsets(rows+rows.map{|t|t.map(&:-@)}+[[0,0,0]], [0]+(4..20).flat_map{|x|[x,-x]},41)
u=779*24**2;v=2421*19**2
check 3*(u+v)==r[1] && 3*114*24==8208 && 3*144*19==8208 && 8208*2816==r[2]
check (u==1242*361+6*3*19)
ts=[]
[[5,[600,830,991]],[6,[670,786,965]],[0,[720,801,900]]].each do |k,c|
 list=centered(k);check_offsets(list,(-k..k),5000)
 list.each{|t|ts<<t.zip(c).map(&:sum)}
end
check ts.size==25 && ts.all?{|t|t.sum==2421}
full=ts.flat_map{|t|t+t.map(&:-@)}+(-514..514).to_a
check full.map{|x|x%2421}.uniq.size==1179
check_offsets(centered(514),(-514..514),2421)
puts "V object counts and offset lists passed"
def lens(n)
 taken=Array.new(n,false);sizes=Hash.new(0)
 (1..(n-1)/2).each do |i|
 next if taken[i]
 k=i;l=0
 loop do
 check !taken[k]
 taken[k]=true;l+=1;k=2*k%n;k=[k,n-k].min
 break if k==i
 end
 sizes[l]+=1
 end
 sizes
end
x=245955;y=1444949
check 4*(x*17**2+y*19**2)==r[3]
e={15516=>1,7758=>3,36=>3,4=>1}
f={30904=>1,3863=>1,40=>1}
w={154520=>4,38630=>17,30904=>19,3863=>2,40=>16,5=>16,4=>35}
s1=lens(x);s2=lens(y)
check e.all?{|k,v|s1[k]>=v} && f.all?{|k,v|s2[k]>=v}
check w.all?{|k,v|v<=s2[k]*19-17*f.fetch(k,0)}
check (e.sum{|k,v|2*k*v}+1)*3*17==r[1] && (f.sum{|k,v|2*k*v}+1)*3*19==r[1]
check (w.sum{|k,v|2*k*v}+1)*19==x*17**2
puts "U doubling orbits and withdrawals passed"
(1..5).each do |d|
 [5,8].each do |v|
 n=18**d-17**d; check n.odd?
 delta=(v==8&&d==1 ? 6 : 0)
 c=(17**d-1-delta)/2;t=(n+1)/2;counts=Hash.new(0)
 k=v==8 ? 7 : 5
 k.times do |i|
 paths=[[(i+1)%k,(i+2)%k]]
 paths<<[(i+3)%k,7] if v==8
 paths.each{|l|[i,*l].combination(2){|q|counts[q.sort]+=n+1}}
 end
 if v==5
 (0...v).to_a.combination(3){|tri|w=tri.combination(2).count{|a,b|[1,4].include?(b-a)}==2 ? (c-2*t)/3 : (c+t)/3
 check w>=0;tri.combination(2){|q|counts[q]+=2*w}}
 else
 z0=(c-t)/2;z=(c-z0)/3
 [[7,0,1,z0],[0,2,4,2*z],[0,3,6,z],[0,1,3,z0-z]].each do |a,b,f,w|
 check w>=0
 7.times{|i|[a,b,f].map{|u|u==7 ? u : (u+i)%7}.combination(2){|q|counts[q.sort]+=2*w}}
 end
 end
 check counts.size==v*(v-1)/2 && counts.values.uniq==[18**d-delta]
 end
end
puts "All ten packet templates passed"
v=Hash.new{|m,k|m[k]=[]}
File.readlines("../first14/tri.rows").each{|s|i,j,k,a,b,c=s.split.map(&:to_i);check (a+c-b)%3==0&&i<j&&j<k;v[[i,j]]<<a;v[[i,k]]<<b;v[[j,k]]<<c}
check v.size==28 && v.all?{|(i,j),vals|vals.sort==(i/4==j/4 ? [1,2] : [0,1,2])}
puts "Trit template passed"
